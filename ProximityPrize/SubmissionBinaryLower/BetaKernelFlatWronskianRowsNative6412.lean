import ProximityPrize.SubmissionBinaryLower.H16FlatFailure6412
import ProximityPrize.SubmissionBinaryLower.BetaKernelAlphaDiscriminantRows6412
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 2600000
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.flatWronskianNative6412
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
def Predicate13 (x : ℕ → ℚ) : Prop := ((((((138870665 : ℚ) + ((-(510 : ℚ)) * (x 4))) + ((-(510 : ℚ)) * (x 5))) + ((9998 : ℚ) * (x 6))) + ((-(510 : ℚ)) * (x 7))) < (0 : ℚ))
def Predicate14 (x : ℕ → ℚ) : Prop := ((x 9) ≤ ((x 11) + (x 1) + (-4 : ℚ)))
def Predicate15 (x : ℕ → ℚ) : Prop := 2097158+16*x 6-2*x 1+4*x 11-4*x 8-12*x 3≤x 8
def Predicate16 (x : ℕ → ℚ) : Prop := 2097158+16*x 6-2*x 1+4*x 11-4*x 8-12*x 3≤x 9
def Predicate17 (x : ℕ → ℚ) : Prop := ((x 9) ≤ (((2 : ℚ) * (x 11)) + ((2 : ℚ) * (x 10)) + (-2 : ℚ)))
def Predicate18 (x : ℕ → ℚ) : Prop := (((((((144113540 : ℚ) + ((-(1 : ℚ)) * (x 2))) + ((-(510 : ℚ)) * (x 4))) + ((-(510 : ℚ)) * (x 5))) + ((9998 : ℚ) * (x 6))) + ((-(510 : ℚ)) * (x 7))) < (0 : ℚ))
def Predicate19 (x : ℕ → ℚ) : Prop := (((((((-(901200128955023562804502 : ℚ)) + ((163269549431531796 : ℚ) * (x 2))) + ((443426896063487068 : ℚ) * (x 4))) + ((221705603680511254 : ℚ) * (x 5))) + ((-(174495697553772392 : ℚ)) * (x 6))) + ((439067498980 : ℚ) * (x 7))) ≤ (0 : ℚ))
def Predicate20 (x : ℕ → ℚ) : Prop := (((((((-(901192555857396458454962 : ℚ)) + ((163269534440117855 : ℚ) * (x 2))) + ((443427548042517594 : ℚ) * (x 4))) + ((221706276017877258 : ℚ) * (x 5))) + ((-(174464837209351428 : ℚ)) * (x 6))) + ((1131761719600 : ℚ) * (x 7))) ≤ (0 : ℚ))
def Predicate21 (x : ℕ → ℚ) : Prop := (((((((-(1802400257090765033390632 : ℚ)) + ((326539098714633751 : ℚ) * (x 2))) + ((886853791723853442 : ℚ) * (x 4))) + ((443411207159469492 : ℚ) * (x 5))) + ((-(348991394948910594 : ℚ)) * (x 6))) + ((878134997960 : ℚ) * (x 7))) ≤ (0 : ℚ))
def Predicate22 (x : ℕ → ℚ) : Prop := (((((((-(1802385110895510824691552 : ℚ)) + ((326539068731805869 : ℚ) * (x 2))) + ((886855095681914494 : ℚ) * (x 4))) + ((443412551834201500 : ℚ) * (x 5))) + ((-(348929674260068666 : ℚ)) * (x 6))) + ((2263523439200 : ℚ) * (x 7))) ≤ (0 : ℚ))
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
    (no : ¬B6412H16Total.EncodedPass wf n₀ n₁ n₃ e) : PriceFailure x :=
  alphaDiscriminant6412.price_failure_extended w a b c d no
def P200 (x : ℕ→ℚ) : Prop := ((((((143919679 : ℚ) + ((-(408 : ℚ)) * (x 4))) + ((-(408 : ℚ)) * (x 5))) + ((16480 : ℚ) * (x 6))) + ((-(408 : ℚ)) * (x 7))) < (0 : ℚ))
def P201 (x : ℕ→ℚ) : Prop := (((((((149162554 : ℚ) + ((-(1 : ℚ)) * (x 2))) + ((-(408 : ℚ)) * (x 4))) + ((-(408 : ℚ)) * (x 5))) + ((16480 : ℚ) * (x 6))) + ((-(408 : ℚ)) * (x 7))) < (0 : ℚ))
def P202 (x : ℕ→ℚ) : Prop := (((((((-(1343817858000463620587964 : ℚ)) + ((242854608529647245 : ℚ) * (x 2))) + ((675688059450702534 : ℚ) * (x 4))) + ((337836351400198460 : ℚ) * (x 5))) + ((-(25259730512728570 : ℚ)) * (x 6))) + ((504127308860 : ℚ) * (x 7))) ≤ (0 : ℚ))
def P203 (x : ℕ→ℚ) : Prop := (((((((-(1343814633358749025243245 : ℚ)) + ((242854597391986072 : ℚ) * (x 2))) + ((675688162542269720 : ℚ) * (x 4))) + ((337836469986064748 : ℚ) * (x 5))) + ((-(25228238919182064 : ℚ)) * (x 6))) + ((638206746848 : ℚ) * (x 7))) ≤ (0 : ℚ))
def P204 (x : ℕ→ℚ) : Prop := (((((((-(2687635715390742770736514 : ℚ)) + ((485709216949020617 : ℚ) * (x 2))) + ((1351376118594594466 : ℚ) * (x 4))) + ((675672702646995220 : ℚ) * (x 5))) + ((-(50519461013989394 : ℚ)) * (x 6))) + ((1008254617720 : ℚ) * (x 7))) ≤ (0 : ℚ))
def P205 (x : ℕ→ℚ) : Prop := (((((((-(2687629266107313580047076 : ℚ)) + ((485709194673698271 : ℚ) * (x 2))) + ((1351376324777728838 : ℚ) * (x 4))) + ((675672939818727796 : ℚ) * (x 5))) + ((-(50456477826896382 : ℚ)) * (x 6))) + ((1276413493696 : ℚ) * (x 7))) ≤ (0 : ℚ))
def FlatPriceFailure (x : ℕ→ℚ) : Prop := P200 x ∨ P201 x ∨ P202 x ∨ P203 x ∨ P204 x ∨ P205 x
private theorem lift_nonneg_flat_price_failure {a : ℤ} (h : (0:ℚ)≤a) : 0≤a := by exact_mod_cast h
theorem flat_price_failure {x : ℕ→ℚ} {wf n₀ n₁ n₃ e : ℤ}
    (w : x 2=wf) (a : x 4=n₀) (b : x 5=n₁) (c : x 6=n₃) (d : x 7=e)
    (no : ¬B6412FlatH16Total.EncodedPass wf n₀ n₁ n₃ e) : FlatPriceFailure x := by
  by_contra h
  apply no
  unfold FlatPriceFailure at h
  push Not at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  unfold P200 at h₁; unfold P201 at h₂; unfold P202 at h₃; unfold P203 at h₄; unfold P204 at h₅; unfold P205 at h₆
  rw [a,b,c,d] at h₁
  rw [w,a,b,c,d] at h₂ h₃ h₄ h₅ h₆
  refine ⟨?_,?_,?_⟩
  · apply lift_nonneg_flat_price_failure; push_cast; linarith only [h₁]
  · apply lift_nonneg_flat_price_failure; push_cast; linarith only [h₂]
  · intro q hq upper
    apply (Int.cast_pos (R := ℚ)).mp
    rcases hq with rfl|rfl <;> cases upper <;> norm_num [B6412FlatH16Total.encodedMargin] <;> push_cast <;>
      linarith only [h₃,h₄,h₅,h₆]
def P100 (x : ℕ→ℚ) : Prop := (-1)*x 1≤0
def P101 (x : ℕ→ℚ) : Prop := -5540540 + (1)*x 2≤0
def P106 (x : ℕ→ℚ) : Prop := -5518542 + (1)*x 2 + (-2)*x 6≤0
private theorem cut0 (x : ℕ→ℚ)
    (h0 : P200 x)
    (h1 : Predicate1 x)
    (h2 : Predicate10 x)
    (h3 : Predicate12 x)
    (h4 : Predicate14 x)
    (h5 : Predicate3 x)
    (h6 : Predicate5 x)
    (h7 : Predicate6 x)
    (h8 : Predicate7 x)
    (h9 : Predicate9 x) : False := by
  unfold P200 at h0
  unfold Predicate1 at h1
  unfold Predicate10 at h2
  unfold Predicate12 at h3
  unfold Predicate14 at h4
  unfold Predicate3 at h5
  unfold Predicate5 at h6
  unfold Predicate6 at h7
  unfold Predicate7 at h8
  unfold Predicate9 at h9
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]

private theorem cut1 (x : ℕ→ℚ)
    (h0 : Predicate1 x)
    (h1 : Predicate10 x)
    (h2 : Predicate12 x)
    (h3 : Predicate13 x)
    (h4 : Predicate14 x)
    (h5 : Predicate3 x)
    (h6 : Predicate5 x)
    (h7 : Predicate6 x)
    (h8 : Predicate7 x)
    (h9 : Predicate9 x) : False := by
  unfold Predicate1 at h0
  unfold Predicate10 at h1
  unfold Predicate12 at h2
  unfold Predicate13 at h3
  unfold Predicate14 at h4
  unfold Predicate3 at h5
  unfold Predicate5 at h6
  unfold Predicate6 at h7
  unfold Predicate7 at h8
  unfold Predicate9 at h9
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]

private theorem cut2 (x : ℕ→ℚ)
    (h0 : P202 x)
    (h1 : Predicate0 x)
    (h2 : Predicate1 x)
    (h3 : Predicate10 x)
    (h4 : Predicate12 x)
    (h5 : Predicate13 x)
    (h6 : Predicate14 x)
    (h7 : Predicate3 x)
    (h8 : Predicate4 x)
    (h9 : Predicate6 x)
    (h10 : Predicate7 x)
    (h11 : Predicate9 x) : False := by
  unfold P202 at h0
  unfold Predicate0 at h1
  unfold Predicate1 at h2
  unfold Predicate10 at h3
  unfold Predicate12 at h4
  unfold Predicate13 at h5
  unfold Predicate14 at h6
  unfold Predicate3 at h7
  unfold Predicate4 at h8
  unfold Predicate6 at h9
  unfold Predicate7 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem cut3 (x : ℕ→ℚ)
    (h0 : P203 x)
    (h1 : Predicate0 x)
    (h2 : Predicate1 x)
    (h3 : Predicate10 x)
    (h4 : Predicate12 x)
    (h5 : Predicate13 x)
    (h6 : Predicate14 x)
    (h7 : Predicate3 x)
    (h8 : Predicate4 x)
    (h9 : Predicate6 x)
    (h10 : Predicate7 x)
    (h11 : Predicate9 x) : False := by
  unfold P203 at h0
  unfold Predicate0 at h1
  unfold Predicate1 at h2
  unfold Predicate10 at h3
  unfold Predicate12 at h4
  unfold Predicate13 at h5
  unfold Predicate14 at h6
  unfold Predicate3 at h7
  unfold Predicate4 at h8
  unfold Predicate6 at h9
  unfold Predicate7 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem cut4 (x : ℕ→ℚ)
    (h0 : P204 x)
    (h1 : Predicate0 x)
    (h2 : Predicate1 x)
    (h3 : Predicate10 x)
    (h4 : Predicate12 x)
    (h5 : Predicate13 x)
    (h6 : Predicate14 x)
    (h7 : Predicate3 x)
    (h8 : Predicate4 x)
    (h9 : Predicate6 x)
    (h10 : Predicate7 x)
    (h11 : Predicate9 x) : False := by
  unfold P204 at h0
  unfold Predicate0 at h1
  unfold Predicate1 at h2
  unfold Predicate10 at h3
  unfold Predicate12 at h4
  unfold Predicate13 at h5
  unfold Predicate14 at h6
  unfold Predicate3 at h7
  unfold Predicate4 at h8
  unfold Predicate6 at h9
  unfold Predicate7 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem cut5 (x : ℕ→ℚ)
    (h0 : P205 x)
    (h1 : Predicate0 x)
    (h2 : Predicate1 x)
    (h3 : Predicate10 x)
    (h4 : Predicate12 x)
    (h5 : Predicate13 x)
    (h6 : Predicate14 x)
    (h7 : Predicate3 x)
    (h8 : Predicate4 x)
    (h9 : Predicate6 x)
    (h10 : Predicate7 x)
    (h11 : Predicate9 x) : False := by
  unfold P205 at h0
  unfold Predicate0 at h1
  unfold Predicate1 at h2
  unfold Predicate10 at h3
  unfold Predicate12 at h4
  unfold Predicate13 at h5
  unfold Predicate14 at h6
  unfold Predicate3 at h7
  unfold Predicate4 at h8
  unfold Predicate6 at h9
  unfold Predicate7 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem cut6 (x : ℕ→ℚ)
    (h0 : P100 x)
    (h1 : P202 x)
    (h2 : Predicate0 x)
    (h3 : Predicate1 x)
    (h4 : Predicate13 x)
    (h5 : Predicate3 x)
    (h6 : Predicate4 x) : False := by
  unfold P100 at h0
  unfold P202 at h1
  unfold Predicate0 at h2
  unfold Predicate1 at h3
  unfold Predicate13 at h4
  unfold Predicate3 at h5
  unfold Predicate4 at h6
  linarith only [h0, h1, h2, h3, h4, h5, h6]

private theorem cut7 (x : ℕ→ℚ)
    (h0 : P100 x)
    (h1 : P203 x)
    (h2 : Predicate0 x)
    (h3 : Predicate1 x)
    (h4 : Predicate13 x)
    (h5 : Predicate3 x)
    (h6 : Predicate4 x) : False := by
  unfold P100 at h0
  unfold P203 at h1
  unfold Predicate0 at h2
  unfold Predicate1 at h3
  unfold Predicate13 at h4
  unfold Predicate3 at h5
  unfold Predicate4 at h6
  linarith only [h0, h1, h2, h3, h4, h5, h6]

private theorem cut8 (x : ℕ→ℚ)
    (h0 : P100 x)
    (h1 : P204 x)
    (h2 : Predicate0 x)
    (h3 : Predicate1 x)
    (h4 : Predicate13 x)
    (h5 : Predicate3 x)
    (h6 : Predicate4 x) : False := by
  unfold P100 at h0
  unfold P204 at h1
  unfold Predicate0 at h2
  unfold Predicate1 at h3
  unfold Predicate13 at h4
  unfold Predicate3 at h5
  unfold Predicate4 at h6
  linarith only [h0, h1, h2, h3, h4, h5, h6]

private theorem cut9 (x : ℕ→ℚ)
    (h0 : P100 x)
    (h1 : P205 x)
    (h2 : Predicate0 x)
    (h3 : Predicate1 x)
    (h4 : Predicate13 x)
    (h5 : Predicate3 x)
    (h6 : Predicate4 x) : False := by
  unfold P100 at h0
  unfold P205 at h1
  unfold Predicate0 at h2
  unfold Predicate1 at h3
  unfold Predicate13 at h4
  unfold Predicate3 at h5
  unfold Predicate4 at h6
  linarith only [h0, h1, h2, h3, h4, h5, h6]

private theorem cut10 (x : ℕ→ℚ)
    (h0 : P100 x)
    (h1 : P200 x)
    (h2 : Predicate1 x)
    (h3 : Predicate3 x)
    (h4 : Predicate5 x)
    (h5 : Predicate6 x) : False := by
  unfold P100 at h0
  unfold P200 at h1
  unfold Predicate1 at h2
  unfold Predicate3 at h3
  unfold Predicate5 at h4
  unfold Predicate6 at h5
  linarith only [h0, h1, h2, h3, h4, h5]

private theorem cut11 (x : ℕ→ℚ)
    (h0 : P100 x)
    (h1 : Predicate1 x)
    (h2 : Predicate13 x)
    (h3 : Predicate3 x)
    (h4 : Predicate5 x)
    (h5 : Predicate6 x) : False := by
  unfold P100 at h0
  unfold Predicate1 at h1
  unfold Predicate13 at h2
  unfold Predicate3 at h3
  unfold Predicate5 at h4
  unfold Predicate6 at h5
  linarith only [h0, h1, h2, h3, h4, h5]

private theorem cut12 (x : ℕ→ℚ)
    (h0 : P200 x)
    (h1 : Predicate1 x)
    (h2 : Predicate10 x)
    (h3 : Predicate12 x)
    (h4 : Predicate17 x)
    (h5 : Predicate3 x)
    (h6 : Predicate5 x)
    (h7 : Predicate6 x)
    (h8 : Predicate8 x)
    (h9 : Predicate9 x) : False := by
  unfold P200 at h0
  unfold Predicate1 at h1
  unfold Predicate10 at h2
  unfold Predicate12 at h3
  unfold Predicate17 at h4
  unfold Predicate3 at h5
  unfold Predicate5 at h6
  unfold Predicate6 at h7
  unfold Predicate8 at h8
  unfold Predicate9 at h9
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]

private theorem cut13 (x : ℕ→ℚ)
    (h0 : Predicate1 x)
    (h1 : Predicate10 x)
    (h2 : Predicate12 x)
    (h3 : Predicate13 x)
    (h4 : Predicate17 x)
    (h5 : Predicate3 x)
    (h6 : Predicate5 x)
    (h7 : Predicate6 x)
    (h8 : Predicate8 x)
    (h9 : Predicate9 x) : False := by
  unfold Predicate1 at h0
  unfold Predicate10 at h1
  unfold Predicate12 at h2
  unfold Predicate13 at h3
  unfold Predicate17 at h4
  unfold Predicate3 at h5
  unfold Predicate5 at h6
  unfold Predicate6 at h7
  unfold Predicate8 at h8
  unfold Predicate9 at h9
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]

private theorem cut14 (x : ℕ→ℚ)
    (h0 : P100 x)
    (h1 : Predicate1 x)
    (h2 : Predicate18 x)
    (h3 : Predicate3 x)
    (h4 : Predicate4 x)
    (h5 : Predicate5 x)
    (h6 : Predicate6 x) : False := by
  unfold P100 at h0
  unfold Predicate1 at h1
  unfold Predicate18 at h2
  unfold Predicate3 at h3
  unfold Predicate4 at h4
  unfold Predicate5 at h5
  unfold Predicate6 at h6
  linarith only [h0, h1, h2, h3, h4, h5, h6]

private theorem cut15 (x : ℕ→ℚ)
    (h0 : P100 x)
    (h1 : P202 x)
    (h2 : Predicate0 x)
    (h3 : Predicate1 x)
    (h4 : Predicate18 x)
    (h5 : Predicate3 x)
    (h6 : Predicate4 x) : False := by
  unfold P100 at h0
  unfold P202 at h1
  unfold Predicate0 at h2
  unfold Predicate1 at h3
  unfold Predicate18 at h4
  unfold Predicate3 at h5
  unfold Predicate4 at h6
  linarith only [h0, h1, h2, h3, h4, h5, h6]

private theorem cut16 (x : ℕ→ℚ)
    (h0 : P100 x)
    (h1 : P203 x)
    (h2 : Predicate0 x)
    (h3 : Predicate1 x)
    (h4 : Predicate18 x)
    (h5 : Predicate3 x)
    (h6 : Predicate4 x) : False := by
  unfold P100 at h0
  unfold P203 at h1
  unfold Predicate0 at h2
  unfold Predicate1 at h3
  unfold Predicate18 at h4
  unfold Predicate3 at h5
  unfold Predicate4 at h6
  linarith only [h0, h1, h2, h3, h4, h5, h6]

private theorem cut17 (x : ℕ→ℚ)
    (h0 : P204 x)
    (h1 : Predicate0 x)
    (h2 : Predicate1 x)
    (h3 : Predicate10 x)
    (h4 : Predicate12 x)
    (h5 : Predicate14 x)
    (h6 : Predicate18 x)
    (h7 : Predicate3 x)
    (h8 : Predicate4 x)
    (h9 : Predicate6 x)
    (h10 : Predicate7 x)
    (h11 : Predicate9 x) : False := by
  unfold P204 at h0
  unfold Predicate0 at h1
  unfold Predicate1 at h2
  unfold Predicate10 at h3
  unfold Predicate12 at h4
  unfold Predicate14 at h5
  unfold Predicate18 at h6
  unfold Predicate3 at h7
  unfold Predicate4 at h8
  unfold Predicate6 at h9
  unfold Predicate7 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem cut18 (x : ℕ→ℚ)
    (h0 : P205 x)
    (h1 : Predicate0 x)
    (h2 : Predicate1 x)
    (h3 : Predicate10 x)
    (h4 : Predicate12 x)
    (h5 : Predicate14 x)
    (h6 : Predicate18 x)
    (h7 : Predicate3 x)
    (h8 : Predicate4 x)
    (h9 : Predicate6 x)
    (h10 : Predicate7 x)
    (h11 : Predicate9 x) : False := by
  unfold P205 at h0
  unfold Predicate0 at h1
  unfold Predicate1 at h2
  unfold Predicate10 at h3
  unfold Predicate12 at h4
  unfold Predicate14 at h5
  unfold Predicate18 at h6
  unfold Predicate3 at h7
  unfold Predicate4 at h8
  unfold Predicate6 at h9
  unfold Predicate7 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem cut19 (x : ℕ→ℚ)
    (h0 : Predicate1 x)
    (h1 : Predicate10 x)
    (h2 : Predicate12 x)
    (h3 : Predicate14 x)
    (h4 : Predicate18 x)
    (h5 : Predicate3 x)
    (h6 : Predicate4 x)
    (h7 : Predicate5 x)
    (h8 : Predicate6 x)
    (h9 : Predicate7 x)
    (h10 : Predicate9 x) : False := by
  unfold Predicate1 at h0
  unfold Predicate10 at h1
  unfold Predicate12 at h2
  unfold Predicate14 at h3
  unfold Predicate18 at h4
  unfold Predicate3 at h5
  unfold Predicate4 at h6
  unfold Predicate5 at h7
  unfold Predicate6 at h8
  unfold Predicate7 at h9
  unfold Predicate9 at h10
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

private theorem cut20 (x : ℕ→ℚ)
    (h0 : P100 x)
    (h1 : P201 x)
    (h2 : Predicate1 x)
    (h3 : Predicate3 x)
    (h4 : Predicate4 x)
    (h5 : Predicate5 x)
    (h6 : Predicate6 x) : False := by
  unfold P100 at h0
  unfold P201 at h1
  unfold Predicate1 at h2
  unfold Predicate3 at h3
  unfold Predicate4 at h4
  unfold Predicate5 at h5
  unfold Predicate6 at h6
  linarith only [h0, h1, h2, h3, h4, h5, h6]

private theorem cut21 (x : ℕ→ℚ)
    (h0 : P100 x)
    (h1 : P204 x)
    (h2 : Predicate0 x)
    (h3 : Predicate1 x)
    (h4 : Predicate18 x)
    (h5 : Predicate3 x)
    (h6 : Predicate4 x) : False := by
  unfold P100 at h0
  unfold P204 at h1
  unfold Predicate0 at h2
  unfold Predicate1 at h3
  unfold Predicate18 at h4
  unfold Predicate3 at h5
  unfold Predicate4 at h6
  linarith only [h0, h1, h2, h3, h4, h5, h6]

private theorem cut22 (x : ℕ→ℚ)
    (h0 : P100 x)
    (h1 : P205 x)
    (h2 : Predicate0 x)
    (h3 : Predicate1 x)
    (h4 : Predicate18 x)
    (h5 : Predicate3 x)
    (h6 : Predicate4 x) : False := by
  unfold P100 at h0
  unfold P205 at h1
  unfold Predicate0 at h2
  unfold Predicate1 at h3
  unfold Predicate18 at h4
  unfold Predicate3 at h5
  unfold Predicate4 at h6
  linarith only [h0, h1, h2, h3, h4, h5, h6]

private theorem cut23 (x : ℕ→ℚ)
    (h0 : Predicate1 x)
    (h1 : Predicate10 x)
    (h2 : Predicate12 x)
    (h3 : Predicate17 x)
    (h4 : Predicate18 x)
    (h5 : Predicate3 x)
    (h6 : Predicate4 x)
    (h7 : Predicate5 x)
    (h8 : Predicate6 x)
    (h9 : Predicate8 x)
    (h10 : Predicate9 x) : False := by
  unfold Predicate1 at h0
  unfold Predicate10 at h1
  unfold Predicate12 at h2
  unfold Predicate17 at h3
  unfold Predicate18 at h4
  unfold Predicate3 at h5
  unfold Predicate4 at h6
  unfold Predicate5 at h7
  unfold Predicate6 at h8
  unfold Predicate8 at h9
  unfold Predicate9 at h10
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

private theorem cut24 (x : ℕ→ℚ)
    (h0 : P201 x)
    (h1 : Predicate0 x)
    (h2 : Predicate1 x)
    (h3 : Predicate10 x)
    (h4 : Predicate12 x)
    (h5 : Predicate14 x)
    (h6 : Predicate19 x)
    (h7 : Predicate3 x)
    (h8 : Predicate4 x)
    (h9 : Predicate6 x)
    (h10 : Predicate7 x)
    (h11 : Predicate9 x) : False := by
  unfold P201 at h0
  unfold Predicate0 at h1
  unfold Predicate1 at h2
  unfold Predicate10 at h3
  unfold Predicate12 at h4
  unfold Predicate14 at h5
  unfold Predicate19 at h6
  unfold Predicate3 at h7
  unfold Predicate4 at h8
  unfold Predicate6 at h9
  unfold Predicate7 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem cut25 (x : ℕ→ℚ)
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

private theorem cut26 (x : ℕ→ℚ)
    (h0 : P203 x)
    (h1 : Predicate0 x)
    (h2 : Predicate1 x)
    (h3 : Predicate10 x)
    (h4 : Predicate11 x)
    (h5 : Predicate12 x)
    (h6 : Predicate14 x)
    (h7 : Predicate2 x)
    (h8 : Predicate4 x)
    (h9 : Predicate5 x)
    (h10 : Predicate7 x)
    (h11 : Predicate9 x) : False := by
  unfold P203 at h0
  unfold Predicate0 at h1
  unfold Predicate1 at h2
  unfold Predicate10 at h3
  unfold Predicate11 at h4
  unfold Predicate12 at h5
  unfold Predicate14 at h6
  unfold Predicate2 at h7
  unfold Predicate4 at h8
  unfold Predicate5 at h9
  unfold Predicate7 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem cut27 (x : ℕ→ℚ)
    (h0 : P106 x)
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
  unfold P106 at h0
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

private theorem cut28 (x : ℕ→ℚ)
    (h0 : P205 x)
    (h1 : Predicate0 x)
    (h2 : Predicate1 x)
    (h3 : Predicate10 x)
    (h4 : Predicate11 x)
    (h5 : Predicate12 x)
    (h6 : Predicate14 x)
    (h7 : Predicate2 x)
    (h8 : Predicate4 x)
    (h9 : Predicate5 x)
    (h10 : Predicate7 x)
    (h11 : Predicate9 x) : False := by
  unfold P205 at h0
  unfold Predicate0 at h1
  unfold Predicate1 at h2
  unfold Predicate10 at h3
  unfold Predicate11 at h4
  unfold Predicate12 at h5
  unfold Predicate14 at h6
  unfold Predicate2 at h7
  unfold Predicate4 at h8
  unfold Predicate5 at h9
  unfold Predicate7 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem cut29 (x : ℕ→ℚ)
    (h0 : P200 x)
    (h1 : Predicate0 x)
    (h2 : Predicate1 x)
    (h3 : Predicate10 x)
    (h4 : Predicate12 x)
    (h5 : Predicate14 x)
    (h6 : Predicate19 x)
    (h7 : Predicate3 x)
    (h8 : Predicate4 x)
    (h9 : Predicate6 x)
    (h10 : Predicate7 x)
    (h11 : Predicate9 x) : False := by
  unfold P200 at h0
  unfold Predicate0 at h1
  unfold Predicate1 at h2
  unfold Predicate10 at h3
  unfold Predicate12 at h4
  unfold Predicate14 at h5
  unfold Predicate19 at h6
  unfold Predicate3 at h7
  unfold Predicate4 at h8
  unfold Predicate6 at h9
  unfold Predicate7 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem cut30 (x : ℕ→ℚ)
    (h0 : P100 x)
    (h1 : P201 x)
    (h2 : Predicate0 x)
    (h3 : Predicate1 x)
    (h4 : Predicate19 x)
    (h5 : Predicate3 x)
    (h6 : Predicate4 x) : False := by
  unfold P100 at h0
  unfold P201 at h1
  unfold Predicate0 at h2
  unfold Predicate1 at h3
  unfold Predicate19 at h4
  unfold Predicate3 at h5
  unfold Predicate4 at h6
  linarith only [h0, h1, h2, h3, h4, h5, h6]

private theorem cut31 (x : ℕ→ℚ)
    (h0 : P100 x)
    (h1 : P200 x)
    (h2 : Predicate0 x)
    (h3 : Predicate1 x)
    (h4 : Predicate19 x)
    (h5 : Predicate3 x)
    (h6 : Predicate4 x) : False := by
  unfold P100 at h0
  unfold P200 at h1
  unfold Predicate0 at h2
  unfold Predicate1 at h3
  unfold Predicate19 at h4
  unfold Predicate3 at h5
  unfold Predicate4 at h6
  linarith only [h0, h1, h2, h3, h4, h5, h6]

private theorem cut32 (x : ℕ→ℚ)
    (h0 : Predicate0 x)
    (h1 : Predicate1 x)
    (h2 : Predicate10 x)
    (h3 : Predicate11 x)
    (h4 : Predicate12 x)
    (h5 : Predicate15 x)
    (h6 : Predicate17 x)
    (h7 : Predicate19 x)
    (h8 : Predicate2 x)
    (h9 : Predicate4 x)
    (h10 : Predicate5 x)
    (h11 : Predicate7 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate1 at h1
  unfold Predicate10 at h2
  unfold Predicate11 at h3
  unfold Predicate12 at h4
  unfold Predicate15 at h5
  unfold Predicate17 at h6
  unfold Predicate19 at h7
  unfold Predicate2 at h8
  unfold Predicate4 at h9
  unfold Predicate5 at h10
  unfold Predicate7 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem cut33 (x : ℕ→ℚ)
    (h0 : P106 x)
    (h1 : Predicate0 x)
    (h2 : Predicate10 x)
    (h3 : Predicate12 x)
    (h4 : Predicate15 x)
    (h5 : Predicate17 x)
    (h6 : Predicate19 x)
    (h7 : Predicate2 x)
    (h8 : Predicate3 x)
    (h9 : Predicate4 x)
    (h10 : Predicate5 x)
    (h11 : Predicate9 x) : False := by
  unfold P106 at h0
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

private theorem cut34 (x : ℕ→ℚ)
    (h0 : P204 x)
    (h1 : Predicate0 x)
    (h2 : Predicate1 x)
    (h3 : Predicate10 x)
    (h4 : Predicate11 x)
    (h5 : Predicate12 x)
    (h6 : Predicate15 x)
    (h7 : Predicate17 x)
    (h8 : Predicate2 x)
    (h9 : Predicate4 x)
    (h10 : Predicate5 x)
    (h11 : Predicate9 x) : False := by
  unfold P204 at h0
  unfold Predicate0 at h1
  unfold Predicate1 at h2
  unfold Predicate10 at h3
  unfold Predicate11 at h4
  unfold Predicate12 at h5
  unfold Predicate15 at h6
  unfold Predicate17 at h7
  unfold Predicate2 at h8
  unfold Predicate4 at h9
  unfold Predicate5 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem cut35 (x : ℕ→ℚ)
    (h0 : P200 x)
    (h1 : Predicate0 x)
    (h2 : Predicate1 x)
    (h3 : Predicate10 x)
    (h4 : Predicate12 x)
    (h5 : Predicate17 x)
    (h6 : Predicate19 x)
    (h7 : Predicate3 x)
    (h8 : Predicate4 x)
    (h9 : Predicate6 x)
    (h10 : Predicate8 x)
    (h11 : Predicate9 x) : False := by
  unfold P200 at h0
  unfold Predicate0 at h1
  unfold Predicate1 at h2
  unfold Predicate10 at h3
  unfold Predicate12 at h4
  unfold Predicate17 at h5
  unfold Predicate19 at h6
  unfold Predicate3 at h7
  unfold Predicate4 at h8
  unfold Predicate6 at h9
  unfold Predicate8 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem cut36 (x : ℕ→ℚ)
    (h0 : P201 x)
    (h1 : Predicate0 x)
    (h2 : Predicate1 x)
    (h3 : Predicate10 x)
    (h4 : Predicate12 x)
    (h5 : Predicate17 x)
    (h6 : Predicate19 x)
    (h7 : Predicate3 x)
    (h8 : Predicate4 x)
    (h9 : Predicate6 x)
    (h10 : Predicate8 x)
    (h11 : Predicate9 x) : False := by
  unfold P201 at h0
  unfold Predicate0 at h1
  unfold Predicate1 at h2
  unfold Predicate10 at h3
  unfold Predicate12 at h4
  unfold Predicate17 at h5
  unfold Predicate19 at h6
  unfold Predicate3 at h7
  unfold Predicate4 at h8
  unfold Predicate6 at h9
  unfold Predicate8 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem cut37 (x : ℕ→ℚ)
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

private theorem cut38 (x : ℕ→ℚ)
    (h0 : P203 x)
    (h1 : Predicate0 x)
    (h2 : Predicate10 x)
    (h3 : Predicate11 x)
    (h4 : Predicate12 x)
    (h5 : Predicate16 x)
    (h6 : Predicate17 x)
    (h7 : Predicate19 x)
    (h8 : Predicate2 x)
    (h9 : Predicate4 x)
    (h10 : Predicate5 x)
    (h11 : Predicate9 x) : False := by
  unfold P203 at h0
  unfold Predicate0 at h1
  unfold Predicate10 at h2
  unfold Predicate11 at h3
  unfold Predicate12 at h4
  unfold Predicate16 at h5
  unfold Predicate17 at h6
  unfold Predicate19 at h7
  unfold Predicate2 at h8
  unfold Predicate4 at h9
  unfold Predicate5 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem cut39 (x : ℕ→ℚ)
    (h0 : P204 x)
    (h1 : Predicate0 x)
    (h2 : Predicate10 x)
    (h3 : Predicate11 x)
    (h4 : Predicate12 x)
    (h5 : Predicate16 x)
    (h6 : Predicate17 x)
    (h7 : Predicate19 x)
    (h8 : Predicate2 x)
    (h9 : Predicate4 x)
    (h10 : Predicate5 x)
    (h11 : Predicate9 x) : False := by
  unfold P204 at h0
  unfold Predicate0 at h1
  unfold Predicate10 at h2
  unfold Predicate11 at h3
  unfold Predicate12 at h4
  unfold Predicate16 at h5
  unfold Predicate17 at h6
  unfold Predicate19 at h7
  unfold Predicate2 at h8
  unfold Predicate4 at h9
  unfold Predicate5 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem cut40 (x : ℕ→ℚ)
    (h0 : P205 x)
    (h1 : Predicate0 x)
    (h2 : Predicate10 x)
    (h3 : Predicate11 x)
    (h4 : Predicate12 x)
    (h5 : Predicate16 x)
    (h6 : Predicate17 x)
    (h7 : Predicate19 x)
    (h8 : Predicate2 x)
    (h9 : Predicate4 x)
    (h10 : Predicate5 x)
    (h11 : Predicate9 x) : False := by
  unfold P205 at h0
  unfold Predicate0 at h1
  unfold Predicate10 at h2
  unfold Predicate11 at h3
  unfold Predicate12 at h4
  unfold Predicate16 at h5
  unfold Predicate17 at h6
  unfold Predicate19 at h7
  unfold Predicate2 at h8
  unfold Predicate4 at h9
  unfold Predicate5 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem cut41 (x : ℕ→ℚ)
    (h0 : P200 x)
    (h1 : Predicate0 x)
    (h2 : Predicate1 x)
    (h3 : Predicate10 x)
    (h4 : Predicate12 x)
    (h5 : Predicate14 x)
    (h6 : Predicate20 x)
    (h7 : Predicate3 x)
    (h8 : Predicate4 x)
    (h9 : Predicate6 x)
    (h10 : Predicate7 x)
    (h11 : Predicate9 x) : False := by
  unfold P200 at h0
  unfold Predicate0 at h1
  unfold Predicate1 at h2
  unfold Predicate10 at h3
  unfold Predicate12 at h4
  unfold Predicate14 at h5
  unfold Predicate20 at h6
  unfold Predicate3 at h7
  unfold Predicate4 at h8
  unfold Predicate6 at h9
  unfold Predicate7 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem cut42 (x : ℕ→ℚ)
    (h0 : P100 x)
    (h1 : P201 x)
    (h2 : Predicate0 x)
    (h3 : Predicate1 x)
    (h4 : Predicate20 x)
    (h5 : Predicate3 x)
    (h6 : Predicate4 x) : False := by
  unfold P100 at h0
  unfold P201 at h1
  unfold Predicate0 at h2
  unfold Predicate1 at h3
  unfold Predicate20 at h4
  unfold Predicate3 at h5
  unfold Predicate4 at h6
  linarith only [h0, h1, h2, h3, h4, h5, h6]

private theorem cut43 (x : ℕ→ℚ)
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

private theorem cut44 (x : ℕ→ℚ)
    (h0 : P106 x)
    (h1 : Predicate0 x)
    (h2 : Predicate10 x)
    (h3 : Predicate12 x)
    (h4 : Predicate14 x)
    (h5 : Predicate2 x)
    (h6 : Predicate20 x)
    (h7 : Predicate3 x)
    (h8 : Predicate4 x)
    (h9 : Predicate5 x)
    (h10 : Predicate7 x)
    (h11 : Predicate9 x) : False := by
  unfold P106 at h0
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

private theorem cut45 (x : ℕ→ℚ)
    (h0 : P201 x)
    (h1 : Predicate0 x)
    (h2 : Predicate1 x)
    (h3 : Predicate10 x)
    (h4 : Predicate12 x)
    (h5 : Predicate14 x)
    (h6 : Predicate20 x)
    (h7 : Predicate3 x)
    (h8 : Predicate4 x)
    (h9 : Predicate6 x)
    (h10 : Predicate7 x)
    (h11 : Predicate9 x) : False := by
  unfold P201 at h0
  unfold Predicate0 at h1
  unfold Predicate1 at h2
  unfold Predicate10 at h3
  unfold Predicate12 at h4
  unfold Predicate14 at h5
  unfold Predicate20 at h6
  unfold Predicate3 at h7
  unfold Predicate4 at h8
  unfold Predicate6 at h9
  unfold Predicate7 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem cut46 (x : ℕ→ℚ)
    (h0 : P100 x)
    (h1 : P200 x)
    (h2 : Predicate0 x)
    (h3 : Predicate1 x)
    (h4 : Predicate20 x)
    (h5 : Predicate3 x)
    (h6 : Predicate4 x) : False := by
  unfold P100 at h0
  unfold P200 at h1
  unfold Predicate0 at h2
  unfold Predicate1 at h3
  unfold Predicate20 at h4
  unfold Predicate3 at h5
  unfold Predicate4 at h6
  linarith only [h0, h1, h2, h3, h4, h5, h6]

private theorem cut47 (x : ℕ→ℚ)
    (h0 : Predicate0 x)
    (h1 : Predicate1 x)
    (h2 : Predicate10 x)
    (h3 : Predicate11 x)
    (h4 : Predicate12 x)
    (h5 : Predicate15 x)
    (h6 : Predicate17 x)
    (h7 : Predicate2 x)
    (h8 : Predicate20 x)
    (h9 : Predicate4 x)
    (h10 : Predicate5 x)
    (h11 : Predicate7 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate1 at h1
  unfold Predicate10 at h2
  unfold Predicate11 at h3
  unfold Predicate12 at h4
  unfold Predicate15 at h5
  unfold Predicate17 at h6
  unfold Predicate2 at h7
  unfold Predicate20 at h8
  unfold Predicate4 at h9
  unfold Predicate5 at h10
  unfold Predicate7 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem cut48 (x : ℕ→ℚ)
    (h0 : P106 x)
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
  unfold P106 at h0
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

private theorem cut49 (x : ℕ→ℚ)
    (h0 : P200 x)
    (h1 : Predicate0 x)
    (h2 : Predicate1 x)
    (h3 : Predicate10 x)
    (h4 : Predicate12 x)
    (h5 : Predicate17 x)
    (h6 : Predicate20 x)
    (h7 : Predicate3 x)
    (h8 : Predicate4 x)
    (h9 : Predicate6 x)
    (h10 : Predicate8 x)
    (h11 : Predicate9 x) : False := by
  unfold P200 at h0
  unfold Predicate0 at h1
  unfold Predicate1 at h2
  unfold Predicate10 at h3
  unfold Predicate12 at h4
  unfold Predicate17 at h5
  unfold Predicate20 at h6
  unfold Predicate3 at h7
  unfold Predicate4 at h8
  unfold Predicate6 at h9
  unfold Predicate8 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem cut50 (x : ℕ→ℚ)
    (h0 : P201 x)
    (h1 : Predicate0 x)
    (h2 : Predicate1 x)
    (h3 : Predicate10 x)
    (h4 : Predicate12 x)
    (h5 : Predicate17 x)
    (h6 : Predicate20 x)
    (h7 : Predicate3 x)
    (h8 : Predicate4 x)
    (h9 : Predicate6 x)
    (h10 : Predicate8 x)
    (h11 : Predicate9 x) : False := by
  unfold P201 at h0
  unfold Predicate0 at h1
  unfold Predicate1 at h2
  unfold Predicate10 at h3
  unfold Predicate12 at h4
  unfold Predicate17 at h5
  unfold Predicate20 at h6
  unfold Predicate3 at h7
  unfold Predicate4 at h8
  unfold Predicate6 at h9
  unfold Predicate8 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem cut51 (x : ℕ→ℚ)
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

private theorem cut52 (x : ℕ→ℚ)
    (h0 : P203 x)
    (h1 : Predicate0 x)
    (h2 : Predicate10 x)
    (h3 : Predicate11 x)
    (h4 : Predicate12 x)
    (h5 : Predicate16 x)
    (h6 : Predicate17 x)
    (h7 : Predicate2 x)
    (h8 : Predicate20 x)
    (h9 : Predicate4 x)
    (h10 : Predicate5 x)
    (h11 : Predicate9 x) : False := by
  unfold P203 at h0
  unfold Predicate0 at h1
  unfold Predicate10 at h2
  unfold Predicate11 at h3
  unfold Predicate12 at h4
  unfold Predicate16 at h5
  unfold Predicate17 at h6
  unfold Predicate2 at h7
  unfold Predicate20 at h8
  unfold Predicate4 at h9
  unfold Predicate5 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem cut53 (x : ℕ→ℚ)
    (h0 : P205 x)
    (h1 : Predicate0 x)
    (h2 : Predicate10 x)
    (h3 : Predicate11 x)
    (h4 : Predicate12 x)
    (h5 : Predicate16 x)
    (h6 : Predicate17 x)
    (h7 : Predicate2 x)
    (h8 : Predicate20 x)
    (h9 : Predicate4 x)
    (h10 : Predicate5 x)
    (h11 : Predicate9 x) : False := by
  unfold P205 at h0
  unfold Predicate0 at h1
  unfold Predicate10 at h2
  unfold Predicate11 at h3
  unfold Predicate12 at h4
  unfold Predicate16 at h5
  unfold Predicate17 at h6
  unfold Predicate2 at h7
  unfold Predicate20 at h8
  unfold Predicate4 at h9
  unfold Predicate5 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem cut54 (x : ℕ→ℚ)
    (h0 : P200 x)
    (h1 : Predicate0 x)
    (h2 : Predicate1 x)
    (h3 : Predicate10 x)
    (h4 : Predicate12 x)
    (h5 : Predicate14 x)
    (h6 : Predicate21 x)
    (h7 : Predicate3 x)
    (h8 : Predicate4 x)
    (h9 : Predicate6 x)
    (h10 : Predicate7 x)
    (h11 : Predicate9 x) : False := by
  unfold P200 at h0
  unfold Predicate0 at h1
  unfold Predicate1 at h2
  unfold Predicate10 at h3
  unfold Predicate12 at h4
  unfold Predicate14 at h5
  unfold Predicate21 at h6
  unfold Predicate3 at h7
  unfold Predicate4 at h8
  unfold Predicate6 at h9
  unfold Predicate7 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem cut55 (x : ℕ→ℚ)
    (h0 : P100 x)
    (h1 : P201 x)
    (h2 : Predicate0 x)
    (h3 : Predicate1 x)
    (h4 : Predicate21 x)
    (h5 : Predicate3 x)
    (h6 : Predicate4 x) : False := by
  unfold P100 at h0
  unfold P201 at h1
  unfold Predicate0 at h2
  unfold Predicate1 at h3
  unfold Predicate21 at h4
  unfold Predicate3 at h5
  unfold Predicate4 at h6
  linarith only [h0, h1, h2, h3, h4, h5, h6]

private theorem cut56 (x : ℕ→ℚ)
    (h0 : Predicate0 x)
    (h1 : Predicate10 x)
    (h2 : Predicate11 x)
    (h3 : Predicate12 x)
    (h4 : Predicate14 x)
    (h5 : Predicate2 x)
    (h6 : Predicate21 x)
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
  unfold Predicate21 at h6
  unfold Predicate3 at h7
  unfold Predicate4 at h8
  unfold Predicate5 at h9
  unfold Predicate7 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem cut57 (x : ℕ→ℚ)
    (h0 : P106 x)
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
  unfold P106 at h0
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

private theorem cut58 (x : ℕ→ℚ)
    (h0 : P106 x)
    (h1 : P205 x)
    (h2 : Predicate0 x)
    (h3 : Predicate10 x)
    (h4 : Predicate12 x)
    (h5 : Predicate14 x)
    (h6 : Predicate2 x)
    (h7 : Predicate3 x)
    (h8 : Predicate4 x)
    (h9 : Predicate5 x)
    (h10 : Predicate7 x)
    (h11 : Predicate9 x) : False := by
  unfold P106 at h0
  unfold P205 at h1
  unfold Predicate0 at h2
  unfold Predicate10 at h3
  unfold Predicate12 at h4
  unfold Predicate14 at h5
  unfold Predicate2 at h6
  unfold Predicate3 at h7
  unfold Predicate4 at h8
  unfold Predicate5 at h9
  unfold Predicate7 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem cut59 (x : ℕ→ℚ)
    (h0 : P106 x)
    (h1 : P203 x)
    (h2 : Predicate0 x)
    (h3 : Predicate10 x)
    (h4 : Predicate12 x)
    (h5 : Predicate14 x)
    (h6 : Predicate2 x)
    (h7 : Predicate3 x)
    (h8 : Predicate4 x)
    (h9 : Predicate5 x)
    (h10 : Predicate7 x)
    (h11 : Predicate9 x) : False := by
  unfold P106 at h0
  unfold P203 at h1
  unfold Predicate0 at h2
  unfold Predicate10 at h3
  unfold Predicate12 at h4
  unfold Predicate14 at h5
  unfold Predicate2 at h6
  unfold Predicate3 at h7
  unfold Predicate4 at h8
  unfold Predicate5 at h9
  unfold Predicate7 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem cut60 (x : ℕ→ℚ)
    (h0 : P204 x)
    (h1 : Predicate0 x)
    (h2 : Predicate1 x)
    (h3 : Predicate10 x)
    (h4 : Predicate11 x)
    (h5 : Predicate12 x)
    (h6 : Predicate14 x)
    (h7 : Predicate2 x)
    (h8 : Predicate4 x)
    (h9 : Predicate5 x)
    (h10 : Predicate7 x)
    (h11 : Predicate9 x) : False := by
  unfold P204 at h0
  unfold Predicate0 at h1
  unfold Predicate1 at h2
  unfold Predicate10 at h3
  unfold Predicate11 at h4
  unfold Predicate12 at h5
  unfold Predicate14 at h6
  unfold Predicate2 at h7
  unfold Predicate4 at h8
  unfold Predicate5 at h9
  unfold Predicate7 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem cut61 (x : ℕ→ℚ)
    (h0 : P100 x)
    (h1 : P200 x)
    (h2 : Predicate0 x)
    (h3 : Predicate1 x)
    (h4 : Predicate21 x)
    (h5 : Predicate3 x)
    (h6 : Predicate4 x) : False := by
  unfold P100 at h0
  unfold P200 at h1
  unfold Predicate0 at h2
  unfold Predicate1 at h3
  unfold Predicate21 at h4
  unfold Predicate3 at h5
  unfold Predicate4 at h6
  linarith only [h0, h1, h2, h3, h4, h5, h6]

private theorem cut62 (x : ℕ→ℚ)
    (h0 : Predicate0 x)
    (h1 : Predicate1 x)
    (h2 : Predicate10 x)
    (h3 : Predicate11 x)
    (h4 : Predicate12 x)
    (h5 : Predicate15 x)
    (h6 : Predicate17 x)
    (h7 : Predicate2 x)
    (h8 : Predicate21 x)
    (h9 : Predicate4 x)
    (h10 : Predicate5 x)
    (h11 : Predicate7 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate1 at h1
  unfold Predicate10 at h2
  unfold Predicate11 at h3
  unfold Predicate12 at h4
  unfold Predicate15 at h5
  unfold Predicate17 at h6
  unfold Predicate2 at h7
  unfold Predicate21 at h8
  unfold Predicate4 at h9
  unfold Predicate5 at h10
  unfold Predicate7 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem cut63 (x : ℕ→ℚ)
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

private theorem cut64 (x : ℕ→ℚ)
    (h0 : P106 x)
    (h1 : Predicate0 x)
    (h2 : Predicate10 x)
    (h3 : Predicate12 x)
    (h4 : Predicate15 x)
    (h5 : Predicate17 x)
    (h6 : Predicate2 x)
    (h7 : Predicate21 x)
    (h8 : Predicate3 x)
    (h9 : Predicate4 x)
    (h10 : Predicate5 x)
    (h11 : Predicate9 x) : False := by
  unfold P106 at h0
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

private theorem cut65 (x : ℕ→ℚ)
    (h0 : P200 x)
    (h1 : Predicate0 x)
    (h2 : Predicate1 x)
    (h3 : Predicate10 x)
    (h4 : Predicate12 x)
    (h5 : Predicate17 x)
    (h6 : Predicate21 x)
    (h7 : Predicate3 x)
    (h8 : Predicate4 x)
    (h9 : Predicate6 x)
    (h10 : Predicate8 x)
    (h11 : Predicate9 x) : False := by
  unfold P200 at h0
  unfold Predicate0 at h1
  unfold Predicate1 at h2
  unfold Predicate10 at h3
  unfold Predicate12 at h4
  unfold Predicate17 at h5
  unfold Predicate21 at h6
  unfold Predicate3 at h7
  unfold Predicate4 at h8
  unfold Predicate6 at h9
  unfold Predicate8 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem cut66 (x : ℕ→ℚ)
    (h0 : P201 x)
    (h1 : Predicate0 x)
    (h2 : Predicate1 x)
    (h3 : Predicate10 x)
    (h4 : Predicate12 x)
    (h5 : Predicate17 x)
    (h6 : Predicate21 x)
    (h7 : Predicate3 x)
    (h8 : Predicate4 x)
    (h9 : Predicate6 x)
    (h10 : Predicate8 x)
    (h11 : Predicate9 x) : False := by
  unfold P201 at h0
  unfold Predicate0 at h1
  unfold Predicate1 at h2
  unfold Predicate10 at h3
  unfold Predicate12 at h4
  unfold Predicate17 at h5
  unfold Predicate21 at h6
  unfold Predicate3 at h7
  unfold Predicate4 at h8
  unfold Predicate6 at h9
  unfold Predicate8 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem cut67 (x : ℕ→ℚ)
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

private theorem cut68 (x : ℕ→ℚ)
    (h0 : P203 x)
    (h1 : Predicate0 x)
    (h2 : Predicate10 x)
    (h3 : Predicate11 x)
    (h4 : Predicate12 x)
    (h5 : Predicate16 x)
    (h6 : Predicate17 x)
    (h7 : Predicate2 x)
    (h8 : Predicate21 x)
    (h9 : Predicate4 x)
    (h10 : Predicate5 x)
    (h11 : Predicate9 x) : False := by
  unfold P203 at h0
  unfold Predicate0 at h1
  unfold Predicate10 at h2
  unfold Predicate11 at h3
  unfold Predicate12 at h4
  unfold Predicate16 at h5
  unfold Predicate17 at h6
  unfold Predicate2 at h7
  unfold Predicate21 at h8
  unfold Predicate4 at h9
  unfold Predicate5 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem cut69 (x : ℕ→ℚ)
    (h0 : P204 x)
    (h1 : Predicate0 x)
    (h2 : Predicate10 x)
    (h3 : Predicate11 x)
    (h4 : Predicate12 x)
    (h5 : Predicate16 x)
    (h6 : Predicate17 x)
    (h7 : Predicate2 x)
    (h8 : Predicate21 x)
    (h9 : Predicate4 x)
    (h10 : Predicate5 x)
    (h11 : Predicate9 x) : False := by
  unfold P204 at h0
  unfold Predicate0 at h1
  unfold Predicate10 at h2
  unfold Predicate11 at h3
  unfold Predicate12 at h4
  unfold Predicate16 at h5
  unfold Predicate17 at h6
  unfold Predicate2 at h7
  unfold Predicate21 at h8
  unfold Predicate4 at h9
  unfold Predicate5 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem cut70 (x : ℕ→ℚ)
    (h0 : P205 x)
    (h1 : Predicate0 x)
    (h2 : Predicate10 x)
    (h3 : Predicate11 x)
    (h4 : Predicate12 x)
    (h5 : Predicate16 x)
    (h6 : Predicate17 x)
    (h7 : Predicate2 x)
    (h8 : Predicate21 x)
    (h9 : Predicate4 x)
    (h10 : Predicate5 x)
    (h11 : Predicate9 x) : False := by
  unfold P205 at h0
  unfold Predicate0 at h1
  unfold Predicate10 at h2
  unfold Predicate11 at h3
  unfold Predicate12 at h4
  unfold Predicate16 at h5
  unfold Predicate17 at h6
  unfold Predicate2 at h7
  unfold Predicate21 at h8
  unfold Predicate4 at h9
  unfold Predicate5 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem cut71 (x : ℕ→ℚ)
    (h0 : P100 x)
    (h1 : P200 x)
    (h2 : Predicate0 x)
    (h3 : Predicate1 x)
    (h4 : Predicate22 x)
    (h5 : Predicate3 x)
    (h6 : Predicate4 x) : False := by
  unfold P100 at h0
  unfold P200 at h1
  unfold Predicate0 at h2
  unfold Predicate1 at h3
  unfold Predicate22 at h4
  unfold Predicate3 at h5
  unfold Predicate4 at h6
  linarith only [h0, h1, h2, h3, h4, h5, h6]

private theorem cut72 (x : ℕ→ℚ)
    (h0 : P201 x)
    (h1 : Predicate0 x)
    (h2 : Predicate1 x)
    (h3 : Predicate10 x)
    (h4 : Predicate12 x)
    (h5 : Predicate14 x)
    (h6 : Predicate22 x)
    (h7 : Predicate3 x)
    (h8 : Predicate4 x)
    (h9 : Predicate6 x)
    (h10 : Predicate7 x)
    (h11 : Predicate9 x) : False := by
  unfold P201 at h0
  unfold Predicate0 at h1
  unfold Predicate1 at h2
  unfold Predicate10 at h3
  unfold Predicate12 at h4
  unfold Predicate14 at h5
  unfold Predicate22 at h6
  unfold Predicate3 at h7
  unfold Predicate4 at h8
  unfold Predicate6 at h9
  unfold Predicate7 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem cut73 (x : ℕ→ℚ)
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

private theorem cut74 (x : ℕ→ℚ)
    (h0 : P106 x)
    (h1 : Predicate0 x)
    (h2 : Predicate10 x)
    (h3 : Predicate12 x)
    (h4 : Predicate14 x)
    (h5 : Predicate2 x)
    (h6 : Predicate22 x)
    (h7 : Predicate3 x)
    (h8 : Predicate4 x)
    (h9 : Predicate5 x)
    (h10 : Predicate7 x)
    (h11 : Predicate9 x) : False := by
  unfold P106 at h0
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

private theorem cut75 (x : ℕ→ℚ)
    (h0 : P200 x)
    (h1 : Predicate0 x)
    (h2 : Predicate1 x)
    (h3 : Predicate10 x)
    (h4 : Predicate12 x)
    (h5 : Predicate14 x)
    (h6 : Predicate22 x)
    (h7 : Predicate3 x)
    (h8 : Predicate4 x)
    (h9 : Predicate6 x)
    (h10 : Predicate7 x)
    (h11 : Predicate9 x) : False := by
  unfold P200 at h0
  unfold Predicate0 at h1
  unfold Predicate1 at h2
  unfold Predicate10 at h3
  unfold Predicate12 at h4
  unfold Predicate14 at h5
  unfold Predicate22 at h6
  unfold Predicate3 at h7
  unfold Predicate4 at h8
  unfold Predicate6 at h9
  unfold Predicate7 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem cut76 (x : ℕ→ℚ)
    (h0 : P100 x)
    (h1 : P201 x)
    (h2 : Predicate0 x)
    (h3 : Predicate1 x)
    (h4 : Predicate22 x)
    (h5 : Predicate3 x)
    (h6 : Predicate4 x) : False := by
  unfold P100 at h0
  unfold P201 at h1
  unfold Predicate0 at h2
  unfold Predicate1 at h3
  unfold Predicate22 at h4
  unfold Predicate3 at h5
  unfold Predicate4 at h6
  linarith only [h0, h1, h2, h3, h4, h5, h6]

private theorem cut77 (x : ℕ→ℚ)
    (h0 : Predicate0 x)
    (h1 : Predicate1 x)
    (h2 : Predicate10 x)
    (h3 : Predicate11 x)
    (h4 : Predicate12 x)
    (h5 : Predicate15 x)
    (h6 : Predicate17 x)
    (h7 : Predicate2 x)
    (h8 : Predicate22 x)
    (h9 : Predicate4 x)
    (h10 : Predicate5 x)
    (h11 : Predicate7 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate1 at h1
  unfold Predicate10 at h2
  unfold Predicate11 at h3
  unfold Predicate12 at h4
  unfold Predicate15 at h5
  unfold Predicate17 at h6
  unfold Predicate2 at h7
  unfold Predicate22 at h8
  unfold Predicate4 at h9
  unfold Predicate5 at h10
  unfold Predicate7 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem cut78 (x : ℕ→ℚ)
    (h0 : P106 x)
    (h1 : Predicate0 x)
    (h2 : Predicate10 x)
    (h3 : Predicate12 x)
    (h4 : Predicate15 x)
    (h5 : Predicate17 x)
    (h6 : Predicate2 x)
    (h7 : Predicate22 x)
    (h8 : Predicate3 x)
    (h9 : Predicate4 x)
    (h10 : Predicate5 x)
    (h11 : Predicate9 x) : False := by
  unfold P106 at h0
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

private theorem cut79 (x : ℕ→ℚ)
    (h0 : P200 x)
    (h1 : Predicate0 x)
    (h2 : Predicate1 x)
    (h3 : Predicate10 x)
    (h4 : Predicate12 x)
    (h5 : Predicate17 x)
    (h6 : Predicate22 x)
    (h7 : Predicate3 x)
    (h8 : Predicate4 x)
    (h9 : Predicate6 x)
    (h10 : Predicate8 x)
    (h11 : Predicate9 x) : False := by
  unfold P200 at h0
  unfold Predicate0 at h1
  unfold Predicate1 at h2
  unfold Predicate10 at h3
  unfold Predicate12 at h4
  unfold Predicate17 at h5
  unfold Predicate22 at h6
  unfold Predicate3 at h7
  unfold Predicate4 at h8
  unfold Predicate6 at h9
  unfold Predicate8 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem cut80 (x : ℕ→ℚ)
    (h0 : P201 x)
    (h1 : Predicate0 x)
    (h2 : Predicate1 x)
    (h3 : Predicate10 x)
    (h4 : Predicate12 x)
    (h5 : Predicate17 x)
    (h6 : Predicate22 x)
    (h7 : Predicate3 x)
    (h8 : Predicate4 x)
    (h9 : Predicate6 x)
    (h10 : Predicate8 x)
    (h11 : Predicate9 x) : False := by
  unfold P201 at h0
  unfold Predicate0 at h1
  unfold Predicate1 at h2
  unfold Predicate10 at h3
  unfold Predicate12 at h4
  unfold Predicate17 at h5
  unfold Predicate22 at h6
  unfold Predicate3 at h7
  unfold Predicate4 at h8
  unfold Predicate6 at h9
  unfold Predicate8 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem cut81 (x : ℕ→ℚ)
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

private theorem cut82 (x : ℕ→ℚ)
    (h0 : P203 x)
    (h1 : Predicate0 x)
    (h2 : Predicate10 x)
    (h3 : Predicate11 x)
    (h4 : Predicate12 x)
    (h5 : Predicate16 x)
    (h6 : Predicate17 x)
    (h7 : Predicate2 x)
    (h8 : Predicate22 x)
    (h9 : Predicate4 x)
    (h10 : Predicate5 x)
    (h11 : Predicate9 x) : False := by
  unfold P203 at h0
  unfold Predicate0 at h1
  unfold Predicate10 at h2
  unfold Predicate11 at h3
  unfold Predicate12 at h4
  unfold Predicate16 at h5
  unfold Predicate17 at h6
  unfold Predicate2 at h7
  unfold Predicate22 at h8
  unfold Predicate4 at h9
  unfold Predicate5 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem cut83 (x : ℕ→ℚ)
    (h0 : P205 x)
    (h1 : Predicate0 x)
    (h2 : Predicate10 x)
    (h3 : Predicate11 x)
    (h4 : Predicate12 x)
    (h5 : Predicate16 x)
    (h6 : Predicate17 x)
    (h7 : Predicate2 x)
    (h8 : Predicate22 x)
    (h9 : Predicate4 x)
    (h10 : Predicate5 x)
    (h11 : Predicate9 x) : False := by
  unfold P205 at h0
  unfold Predicate0 at h1
  unfold Predicate10 at h2
  unfold Predicate11 at h3
  unfold Predicate12 at h4
  unfold Predicate16 at h5
  unfold Predicate17 at h6
  unfold Predicate2 at h7
  unfold Predicate22 at h8
  unfold Predicate4 at h9
  unfold Predicate5 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

theorem exclude_rows (x : ℕ→ℚ) (source : NativeRows x) (_r100 : P100 x) (r101 : P101 x) (r106 : P106 x)
    (f0 : PriceFailure x) (f1 : CompanionUpper x) (f2 : PolarLower x) (f3 : FlatPriceFailure x) : False := by
  rcases f0 with f0c|f0c|f0c|f0c|f0c|f0c <;> rcases f1 with f1c|f1c <;> rcases f2 with f2c|f2c <;> rcases f3 with f3c|f3c|f3c|f3c|f3c|f3c
  · exact cut0 x f3c source.row1 source.row10 source.row12 f1c source.row3 source.row5 source.row6 source.row7 source.row9
  · exact cut1 x source.row1 source.row10 source.row12 f0c f1c source.row3 source.row5 source.row6 source.row7 source.row9
  · exact cut2 x f3c source.row0 source.row1 source.row10 source.row12 f0c f1c source.row3 source.row4 source.row6 source.row7 source.row9
  · exact cut3 x f3c source.row0 source.row1 source.row10 source.row12 f0c f1c source.row3 source.row4 source.row6 source.row7 source.row9
  · exact cut4 x f3c source.row0 source.row1 source.row10 source.row12 f0c f1c source.row3 source.row4 source.row6 source.row7 source.row9
  · exact cut5 x f3c source.row0 source.row1 source.row10 source.row12 f0c f1c source.row3 source.row4 source.row6 source.row7 source.row9
  · exact cut0 x f3c source.row1 source.row10 source.row12 f1c source.row3 source.row5 source.row6 source.row7 source.row9
  · exact cut1 x source.row1 source.row10 source.row12 f0c f1c source.row3 source.row5 source.row6 source.row7 source.row9
  · exact cut6 x _r100 f3c source.row0 source.row1 f0c source.row3 source.row4
  · exact cut7 x _r100 f3c source.row0 source.row1 f0c source.row3 source.row4
  · exact cut8 x _r100 f3c source.row0 source.row1 f0c source.row3 source.row4
  · exact cut9 x _r100 f3c source.row0 source.row1 f0c source.row3 source.row4
  · exact cut10 x _r100 f3c source.row1 source.row3 source.row5 source.row6
  · exact cut11 x _r100 source.row1 f0c source.row3 source.row5 source.row6
  · exact cut6 x _r100 f3c source.row0 source.row1 f0c source.row3 source.row4
  · exact cut7 x _r100 f3c source.row0 source.row1 f0c source.row3 source.row4
  · exact cut8 x _r100 f3c source.row0 source.row1 f0c source.row3 source.row4
  · exact cut9 x _r100 f3c source.row0 source.row1 f0c source.row3 source.row4
  · exact cut12 x f3c source.row1 source.row10 source.row12 f1c source.row3 source.row5 source.row6 source.row8 source.row9
  · exact cut13 x source.row1 source.row10 source.row12 f0c f1c source.row3 source.row5 source.row6 source.row8 source.row9
  · exact cut6 x _r100 f3c source.row0 source.row1 f0c source.row3 source.row4
  · exact cut7 x _r100 f3c source.row0 source.row1 f0c source.row3 source.row4
  · exact cut8 x _r100 f3c source.row0 source.row1 f0c source.row3 source.row4
  · exact cut9 x _r100 f3c source.row0 source.row1 f0c source.row3 source.row4
  · exact cut10 x _r100 f3c source.row1 source.row3 source.row5 source.row6
  · exact cut14 x _r100 source.row1 f0c source.row3 source.row4 source.row5 source.row6
  · exact cut15 x _r100 f3c source.row0 source.row1 f0c source.row3 source.row4
  · exact cut16 x _r100 f3c source.row0 source.row1 f0c source.row3 source.row4
  · exact cut17 x f3c source.row0 source.row1 source.row10 source.row12 f1c f0c source.row3 source.row4 source.row6 source.row7 source.row9
  · exact cut18 x f3c source.row0 source.row1 source.row10 source.row12 f1c f0c source.row3 source.row4 source.row6 source.row7 source.row9
  · exact cut0 x f3c source.row1 source.row10 source.row12 f1c source.row3 source.row5 source.row6 source.row7 source.row9
  · exact cut19 x source.row1 source.row10 source.row12 f1c f0c source.row3 source.row4 source.row5 source.row6 source.row7 source.row9
  · exact cut15 x _r100 f3c source.row0 source.row1 f0c source.row3 source.row4
  · exact cut16 x _r100 f3c source.row0 source.row1 f0c source.row3 source.row4
  · exact cut17 x f3c source.row0 source.row1 source.row10 source.row12 f1c f0c source.row3 source.row4 source.row6 source.row7 source.row9
  · exact cut18 x f3c source.row0 source.row1 source.row10 source.row12 f1c f0c source.row3 source.row4 source.row6 source.row7 source.row9
  · exact cut10 x _r100 f3c source.row1 source.row3 source.row5 source.row6
  · exact cut20 x _r100 f3c source.row1 source.row3 source.row4 source.row5 source.row6
  · exact cut15 x _r100 f3c source.row0 source.row1 f0c source.row3 source.row4
  · exact cut16 x _r100 f3c source.row0 source.row1 f0c source.row3 source.row4
  · exact cut21 x _r100 f3c source.row0 source.row1 f0c source.row3 source.row4
  · exact cut22 x _r100 f3c source.row0 source.row1 f0c source.row3 source.row4
  · exact cut12 x f3c source.row1 source.row10 source.row12 f1c source.row3 source.row5 source.row6 source.row8 source.row9
  · exact cut23 x source.row1 source.row10 source.row12 f1c f0c source.row3 source.row4 source.row5 source.row6 source.row8 source.row9
  · exact cut15 x _r100 f3c source.row0 source.row1 f0c source.row3 source.row4
  · exact cut16 x _r100 f3c source.row0 source.row1 f0c source.row3 source.row4
  · exact cut21 x _r100 f3c source.row0 source.row1 f0c source.row3 source.row4
  · exact cut22 x _r100 f3c source.row0 source.row1 f0c source.row3 source.row4
  · exact cut0 x f3c source.row1 source.row10 source.row12 f1c source.row3 source.row5 source.row6 source.row7 source.row9
  · exact cut24 x f3c source.row0 source.row1 source.row10 source.row12 f1c f0c source.row3 source.row4 source.row6 source.row7 source.row9
  · exact cut25 x source.row0 source.row10 source.row11 source.row12 f1c f0c source.row2 source.row3 source.row4 source.row5 source.row7 source.row9
  · exact cut26 x f3c source.row0 source.row1 source.row10 source.row11 source.row12 f1c source.row2 source.row4 source.row5 source.row7 source.row9
  · exact cut27 x r106 source.row0 source.row10 source.row12 f1c f0c source.row2 source.row3 source.row4 source.row5 source.row7 source.row9
  · exact cut28 x f3c source.row0 source.row1 source.row10 source.row11 source.row12 f1c source.row2 source.row4 source.row5 source.row7 source.row9
  · exact cut29 x f3c source.row0 source.row1 source.row10 source.row12 f1c f0c source.row3 source.row4 source.row6 source.row7 source.row9
  · exact cut30 x _r100 f3c source.row0 source.row1 f0c source.row3 source.row4
  · exact cut25 x source.row0 source.row10 source.row11 source.row12 f1c f0c source.row2 source.row3 source.row4 source.row5 source.row7 source.row9
  · exact cut26 x f3c source.row0 source.row1 source.row10 source.row11 source.row12 f1c source.row2 source.row4 source.row5 source.row7 source.row9
  · exact cut27 x r106 source.row0 source.row10 source.row12 f1c f0c source.row2 source.row3 source.row4 source.row5 source.row7 source.row9
  · exact cut28 x f3c source.row0 source.row1 source.row10 source.row11 source.row12 f1c source.row2 source.row4 source.row5 source.row7 source.row9
  · exact cut31 x _r100 f3c source.row0 source.row1 f0c source.row3 source.row4
  · exact cut30 x _r100 f3c source.row0 source.row1 f0c source.row3 source.row4
  · exact cut32 x source.row0 source.row1 source.row10 source.row11 source.row12 f2c f1c f0c source.row2 source.row4 source.row5 source.row7
  · exact cut33 x r106 source.row0 source.row10 source.row12 f2c f1c f0c source.row2 source.row3 source.row4 source.row5 source.row9
  · exact cut34 x f3c source.row0 source.row1 source.row10 source.row11 source.row12 f2c f1c source.row2 source.row4 source.row5 source.row9
  · exact cut33 x r106 source.row0 source.row10 source.row12 f2c f1c f0c source.row2 source.row3 source.row4 source.row5 source.row9
  · exact cut35 x f3c source.row0 source.row1 source.row10 source.row12 f1c f0c source.row3 source.row4 source.row6 source.row8 source.row9
  · exact cut36 x f3c source.row0 source.row1 source.row10 source.row12 f1c f0c source.row3 source.row4 source.row6 source.row8 source.row9
  · exact cut37 x source.row0 source.row10 source.row11 source.row12 f2c f1c f0c source.row2 source.row3 source.row4 source.row5 source.row9
  · exact cut38 x f3c source.row0 source.row10 source.row11 source.row12 f2c f1c f0c source.row2 source.row4 source.row5 source.row9
  · exact cut39 x f3c source.row0 source.row10 source.row11 source.row12 f2c f1c f0c source.row2 source.row4 source.row5 source.row9
  · exact cut40 x f3c source.row0 source.row10 source.row11 source.row12 f2c f1c f0c source.row2 source.row4 source.row5 source.row9
  · exact cut41 x f3c source.row0 source.row1 source.row10 source.row12 f1c f0c source.row3 source.row4 source.row6 source.row7 source.row9
  · exact cut42 x _r100 f3c source.row0 source.row1 f0c source.row3 source.row4
  · exact cut43 x source.row0 source.row10 source.row11 source.row12 f1c source.row2 f0c source.row3 source.row4 source.row5 source.row7 source.row9
  · exact cut26 x f3c source.row0 source.row1 source.row10 source.row11 source.row12 f1c source.row2 source.row4 source.row5 source.row7 source.row9
  · exact cut44 x r106 source.row0 source.row10 source.row12 f1c source.row2 f0c source.row3 source.row4 source.row5 source.row7 source.row9
  · exact cut28 x f3c source.row0 source.row1 source.row10 source.row11 source.row12 f1c source.row2 source.row4 source.row5 source.row7 source.row9
  · exact cut41 x f3c source.row0 source.row1 source.row10 source.row12 f1c f0c source.row3 source.row4 source.row6 source.row7 source.row9
  · exact cut45 x f3c source.row0 source.row1 source.row10 source.row12 f1c f0c source.row3 source.row4 source.row6 source.row7 source.row9
  · exact cut43 x source.row0 source.row10 source.row11 source.row12 f1c source.row2 f0c source.row3 source.row4 source.row5 source.row7 source.row9
  · exact cut26 x f3c source.row0 source.row1 source.row10 source.row11 source.row12 f1c source.row2 source.row4 source.row5 source.row7 source.row9
  · exact cut44 x r106 source.row0 source.row10 source.row12 f1c source.row2 f0c source.row3 source.row4 source.row5 source.row7 source.row9
  · exact cut28 x f3c source.row0 source.row1 source.row10 source.row11 source.row12 f1c source.row2 source.row4 source.row5 source.row7 source.row9
  · exact cut46 x _r100 f3c source.row0 source.row1 f0c source.row3 source.row4
  · exact cut42 x _r100 f3c source.row0 source.row1 f0c source.row3 source.row4
  · exact cut47 x source.row0 source.row1 source.row10 source.row11 source.row12 f2c f1c source.row2 f0c source.row4 source.row5 source.row7
  · exact cut48 x r106 source.row0 source.row10 source.row12 f2c f1c source.row2 f0c source.row3 source.row4 source.row5 source.row9
  · exact cut34 x f3c source.row0 source.row1 source.row10 source.row11 source.row12 f2c f1c source.row2 source.row4 source.row5 source.row9
  · exact cut48 x r106 source.row0 source.row10 source.row12 f2c f1c source.row2 f0c source.row3 source.row4 source.row5 source.row9
  · exact cut49 x f3c source.row0 source.row1 source.row10 source.row12 f1c f0c source.row3 source.row4 source.row6 source.row8 source.row9
  · exact cut50 x f3c source.row0 source.row1 source.row10 source.row12 f1c f0c source.row3 source.row4 source.row6 source.row8 source.row9
  · exact cut51 x source.row0 source.row10 source.row11 source.row12 f2c f1c source.row2 f0c source.row3 source.row4 source.row5 source.row9
  · exact cut52 x f3c source.row0 source.row10 source.row11 source.row12 f2c f1c source.row2 f0c source.row4 source.row5 source.row9
  · exact cut51 x source.row0 source.row10 source.row11 source.row12 f2c f1c source.row2 f0c source.row3 source.row4 source.row5 source.row9
  · exact cut53 x f3c source.row0 source.row10 source.row11 source.row12 f2c f1c source.row2 f0c source.row4 source.row5 source.row9
  · exact cut54 x f3c source.row0 source.row1 source.row10 source.row12 f1c f0c source.row3 source.row4 source.row6 source.row7 source.row9
  · exact cut55 x _r100 f3c source.row0 source.row1 f0c source.row3 source.row4
  · exact cut56 x source.row0 source.row10 source.row11 source.row12 f1c source.row2 f0c source.row3 source.row4 source.row5 source.row7 source.row9
  · exact cut26 x f3c source.row0 source.row1 source.row10 source.row11 source.row12 f1c source.row2 source.row4 source.row5 source.row7 source.row9
  · exact cut57 x r106 source.row0 source.row10 source.row12 f1c source.row2 f0c source.row3 source.row4 source.row5 source.row7 source.row9
  · exact cut58 x r106 f3c source.row0 source.row10 source.row12 f1c source.row2 source.row3 source.row4 source.row5 source.row7 source.row9
  · exact cut54 x f3c source.row0 source.row1 source.row10 source.row12 f1c f0c source.row3 source.row4 source.row6 source.row7 source.row9
  · exact cut55 x _r100 f3c source.row0 source.row1 f0c source.row3 source.row4
  · exact cut56 x source.row0 source.row10 source.row11 source.row12 f1c source.row2 f0c source.row3 source.row4 source.row5 source.row7 source.row9
  · exact cut59 x r106 f3c source.row0 source.row10 source.row12 f1c source.row2 source.row3 source.row4 source.row5 source.row7 source.row9
  · exact cut60 x f3c source.row0 source.row1 source.row10 source.row11 source.row12 f1c source.row2 source.row4 source.row5 source.row7 source.row9
  · exact cut57 x r106 source.row0 source.row10 source.row12 f1c source.row2 f0c source.row3 source.row4 source.row5 source.row7 source.row9
  · exact cut61 x _r100 f3c source.row0 source.row1 f0c source.row3 source.row4
  · exact cut55 x _r100 f3c source.row0 source.row1 f0c source.row3 source.row4
  · exact cut62 x source.row0 source.row1 source.row10 source.row11 source.row12 f2c f1c source.row2 f0c source.row4 source.row5 source.row7
  · exact cut63 x source.row0 source.row10 source.row11 source.row12 f2c f1c source.row2 f0c source.row3 source.row4 source.row5 source.row9
  · exact cut34 x f3c source.row0 source.row1 source.row10 source.row11 source.row12 f2c f1c source.row2 source.row4 source.row5 source.row9
  · exact cut64 x r106 source.row0 source.row10 source.row12 f2c f1c source.row2 f0c source.row3 source.row4 source.row5 source.row9
  · exact cut65 x f3c source.row0 source.row1 source.row10 source.row12 f1c f0c source.row3 source.row4 source.row6 source.row8 source.row9
  · exact cut66 x f3c source.row0 source.row1 source.row10 source.row12 f1c f0c source.row3 source.row4 source.row6 source.row8 source.row9
  · exact cut67 x source.row0 source.row10 source.row11 source.row12 f2c f1c source.row2 f0c source.row3 source.row4 source.row5 source.row9
  · exact cut68 x f3c source.row0 source.row10 source.row11 source.row12 f2c f1c source.row2 f0c source.row4 source.row5 source.row9
  · exact cut69 x f3c source.row0 source.row10 source.row11 source.row12 f2c f1c source.row2 f0c source.row4 source.row5 source.row9
  · exact cut70 x f3c source.row0 source.row10 source.row11 source.row12 f2c f1c source.row2 f0c source.row4 source.row5 source.row9
  · exact cut71 x _r100 f3c source.row0 source.row1 f0c source.row3 source.row4
  · exact cut72 x f3c source.row0 source.row1 source.row10 source.row12 f1c f0c source.row3 source.row4 source.row6 source.row7 source.row9
  · exact cut73 x source.row0 source.row10 source.row11 source.row12 f1c source.row2 f0c source.row3 source.row4 source.row5 source.row7 source.row9
  · exact cut26 x f3c source.row0 source.row1 source.row10 source.row11 source.row12 f1c source.row2 source.row4 source.row5 source.row7 source.row9
  · exact cut74 x r106 source.row0 source.row10 source.row12 f1c source.row2 f0c source.row3 source.row4 source.row5 source.row7 source.row9
  · exact cut28 x f3c source.row0 source.row1 source.row10 source.row11 source.row12 f1c source.row2 source.row4 source.row5 source.row7 source.row9
  · exact cut75 x f3c source.row0 source.row1 source.row10 source.row12 f1c f0c source.row3 source.row4 source.row6 source.row7 source.row9
  · exact cut76 x _r100 f3c source.row0 source.row1 f0c source.row3 source.row4
  · exact cut73 x source.row0 source.row10 source.row11 source.row12 f1c source.row2 f0c source.row3 source.row4 source.row5 source.row7 source.row9
  · exact cut26 x f3c source.row0 source.row1 source.row10 source.row11 source.row12 f1c source.row2 source.row4 source.row5 source.row7 source.row9
  · exact cut74 x r106 source.row0 source.row10 source.row12 f1c source.row2 f0c source.row3 source.row4 source.row5 source.row7 source.row9
  · exact cut28 x f3c source.row0 source.row1 source.row10 source.row11 source.row12 f1c source.row2 source.row4 source.row5 source.row7 source.row9
  · exact cut71 x _r100 f3c source.row0 source.row1 f0c source.row3 source.row4
  · exact cut76 x _r100 f3c source.row0 source.row1 f0c source.row3 source.row4
  · exact cut77 x source.row0 source.row1 source.row10 source.row11 source.row12 f2c f1c source.row2 f0c source.row4 source.row5 source.row7
  · exact cut78 x r106 source.row0 source.row10 source.row12 f2c f1c source.row2 f0c source.row3 source.row4 source.row5 source.row9
  · exact cut34 x f3c source.row0 source.row1 source.row10 source.row11 source.row12 f2c f1c source.row2 source.row4 source.row5 source.row9
  · exact cut78 x r106 source.row0 source.row10 source.row12 f2c f1c source.row2 f0c source.row3 source.row4 source.row5 source.row9
  · exact cut79 x f3c source.row0 source.row1 source.row10 source.row12 f1c f0c source.row3 source.row4 source.row6 source.row8 source.row9
  · exact cut80 x f3c source.row0 source.row1 source.row10 source.row12 f1c f0c source.row3 source.row4 source.row6 source.row8 source.row9
  · exact cut81 x source.row0 source.row10 source.row11 source.row12 f2c f1c source.row2 f0c source.row3 source.row4 source.row5 source.row9
  · exact cut82 x f3c source.row0 source.row10 source.row11 source.row12 f2c f1c source.row2 f0c source.row4 source.row5 source.row9
  · exact cut81 x source.row0 source.row10 source.row11 source.row12 f2c f1c source.row2 f0c source.row3 source.row4 source.row5 source.row9
  · exact cut83 x f3c source.row0 source.row10 source.row11 source.row12 f2c f1c source.row2 f0c source.row4 source.row5 source.row9

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.flatWronskianNative6412
