import ProximityPrize.SubmissionBinaryLower.H16FlatFailure6412
import ProximityPrize.SubmissionBinaryLower.H16ExtendedFailure6412
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 2600000
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.flatWronskianNative6412
def Predicate0 (x : ℕ → ℚ) : Prop := ((x 4) ≥ (0 : ℚ))
def Predicate1 (x : ℕ → ℚ) : Prop := ((x 6) ≥ (0 : ℚ))
def Predicate2 (x : ℕ → ℚ) : Prop := ((x 7) ≥ (0 : ℚ))
def Predicate3 (x : ℕ → ℚ) : Prop := (((x 7) + ((3 : ℚ) * (x 6))) ≤ (71152 : ℚ))
def Predicate4 (x : ℕ → ℚ) : Prop := ((x 2) = ((x 1) + (5242874 : ℚ)))
def Predicate5 (x : ℕ → ℚ) : Prop := ((x 3) = ((x 4) + (x 5)))
def Predicate6 (x : ℕ → ℚ) : Prop := (((x 1) + ((2 : ℚ) * (x 3))) < (421270 : ℚ))
def Predicate7 (x : ℕ → ℚ) : Prop := ((x 10) ≥ (0 : ℚ))
def Predicate8 (x : ℕ → ℚ) : Prop := ((x 11) ≥ (0 : ℚ))
def Predicate9 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 11)) + (x 10) + (3 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
def Predicate10 (x : ℕ → ℚ) : Prop := (((x 8) + (x 10) + (5 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
def Predicate11 (x : ℕ → ℚ) : Prop := ((0 : ℚ) ≤ (x 5))
def Predicate12 (x : ℕ → ℚ) : Prop := (((2097152 : ℚ) + (x 11) + ((2 : ℚ) * (x 6))) ≤ (((2 : ℚ) * (x 9)) + ((2 : ℚ) * (x 8)) + ((8 : ℚ) * (x 3))))
def Predicate13 (x : ℕ → ℚ) : Prop := (((((((137152119 : ℚ) + ((-(560 : ℚ)) * (x 4))) + ((-(560 : ℚ)) * (x 5))) + ((11040 : ℚ) * (x 6))) + ((-(560 : ℚ)) * (x 7))) < (0 : ℚ)))
def Predicate14 (x : ℕ → ℚ) : Prop := ((x 9) ≤ ((x 11) + (x 1) + (-4 : ℚ)))
def Predicate15 (x : ℕ → ℚ) : Prop := 2097158+16*x 6-2*x 1+4*x 11-4*x 8-12*x 3≤x 8
def Predicate16 (x : ℕ → ℚ) : Prop := 2097158+16*x 6-2*x 1+4*x 11-4*x 8-12*x 3≤x 9
def Predicate17 (x : ℕ → ℚ) : Prop := ((x 9) ≤ (((2 : ℚ) * (x 11)) + ((2 : ℚ) * (x 10)) + (-2 : ℚ)))
def Predicate18 (x : ℕ → ℚ) : Prop := ((((((((142394994 : ℚ) + ((-(1 : ℚ)) * (x 2))) + ((-(560 : ℚ)) * (x 4))) + ((-(560 : ℚ)) * (x 5))) + ((11040 : ℚ) * (x 6))) + ((-(560 : ℚ)) * (x 7))) < (0 : ℚ)))
def Predicate19 (x : ℕ → ℚ) : Prop := ((((((((-(982422297385808099218762 : ℚ)) + ((177898585300154348 : ℚ) * (x 2))) + ((482751154800452556 : ℚ) * (x 4))) + ((241367809125138856 : ℚ) * (x 5))) + ((-(192309215935519136 : ℚ)) * (x 6))) + ((582159056360 : ℚ) * (x 7))) ≤ (0 : ℚ)))
def Predicate20 (x : ℕ → ℚ) : Prop := ((((((((-(982412198537564758411498 : ℚ)) + ((177898567021214546 : ℚ) * (x 2))) + ((482752056481741874 : ℚ) * (x 4))) + ((241368735608200274 : ℚ) * (x 5))) + ((-(192267887665847912 : ℚ)) * (x 6))) + ((1533442233680 : ℚ) * (x 7))) ≤ (0 : ℚ)))
def Predicate21 (x : ℕ → ℚ) : Prop := ((((((((-(1964844593772189943235870 : ℚ)) + ((355797170419329094 : ℚ) * (x 2))) + ((965502309109797310 : ℚ) * (x 4))) + ((482735618004732010 : ℚ) * (x 5))) + ((-(384618431675400568 : ℚ)) * (x 6))) + ((1164318112720 : ℚ) * (x 7))) ≤ (0 : ℚ)))
def Predicate22 (x : ℕ → ℚ) : Prop := ((((((((-(1964824396075703261621342 : ℚ)) + ((355797133861449490 : ℚ) * (x 2))) + ((965504112472375946 : ℚ) * (x 4))) + ((482737470970854846 : ℚ) * (x 5))) + ((-(384535775136058120 : ℚ)) * (x 6))) + ((3066884467360 : ℚ) * (x 7))) ≤ (0 : ℚ)))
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
    (no : ¬B6412H16Total.EncodedPass wf n₀ n₁ n₃ e) : PriceFailure x := by
  by_contra h; apply no; unfold PriceFailure at h; push_neg at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  unfold Predicate13 at h₁; unfold Predicate18 at h₂; unfold Predicate19 at h₃; unfold Predicate20 at h₄; unfold Predicate21 at h₅; unfold Predicate22 at h₆
  rw [a,b,c,d] at h₁; rw [w,a,b,c,d] at h₂ h₃ h₄ h₅ h₆
  refine ⟨(Int.cast_nonneg_iff (R := ℚ)).mp (by push_cast; linarith only [h₁]), (Int.cast_nonneg_iff (R := ℚ)).mp (by push_cast; linarith only [h₂]), ?_⟩
  intro q hq upper; apply (Int.cast_pos (R := ℚ)).mp
  rcases hq with rfl|rfl <;> cases upper <;> norm_num [B6412H16Total.encodedMargin] <;> push_cast <;> linarith only [h₃,h₄,h₅,h₆]
def P200 (x : ℕ→ℚ) : Prop := (((((((212078822 : ℚ) + ((-(408 : ℚ)) * (x 4))) + ((-(408 : ℚ)) * (x 5))) + ((16480 : ℚ) * (x 6))) + ((-(408 : ℚ)) * (x 7))) < (0 : ℚ)))
def P201 (x : ℕ→ℚ) : Prop := ((((((((217321697 : ℚ) + ((-(1 : ℚ)) * (x 2))) + ((-(408 : ℚ)) * (x 4))) + ((-(408 : ℚ)) * (x 5))) + ((16480 : ℚ) * (x 6))) + ((-(408 : ℚ)) * (x 7))) < (0 : ℚ)))
def P202 (x : ℕ→ℚ) : Prop := ((((((((-(1343736390957626095925408 : ℚ)) + ((242555290617959096 : ℚ) * (x 2))) + ((675682675509722052 : ℚ) * (x 4))) + ((337833658404767960 : ℚ) * (x 5))) + ((-(28048886042147584 : ℚ)) * (x 6))) + ((501951098060 : ℚ) * (x 7))) ≤ (0 : ℚ)))
def P203 (x : ℕ→ℚ) : Prop := ((((((((-(1343733273830403654052188 : ℚ)) + ((242555279493936660 : ℚ) * (x 2))) + ((675682778599723334 : ℚ) * (x 4))) + ((337833776989068344 : ℚ) * (x 5))) + ((-(28017624781157438 : ℚ)) * (x 6))) + ((636028970144 : ℚ) * (x 7))) ≤ (0 : ℚ)))
def P204 (x : ℕ→ℚ) : Prop := ((((((((-(2687472781305099863297356 : ℚ)) + ((485110581125779356 : ℚ) * (x 2))) + ((1351365350712633502 : ℚ) * (x 4))) + ((675667316656134220 : ℚ) * (x 5))) + ((-(56097772071560822 : ℚ)) * (x 6))) + ((1003902196120 : ℚ) * (x 7))) ≤ (0 : ℚ)))
def P205 (x : ℕ→ℚ) : Prop := ((((((((-(2687466547050654979550916 : ℚ)) + ((485110558877734484 : ℚ) * (x 2))) + ((1351365556892636066 : ℚ) * (x 4))) + ((675667553824734988 : ℚ) * (x 5))) + ((-(56035249549580530 : ℚ)) * (x 6))) + ((1272057940288 : ℚ) * (x 7))) ≤ (0 : ℚ)))
def FlatPriceFailure (x : ℕ→ℚ) : Prop := P200 x ∨ P201 x ∨ P202 x ∨ P203 x ∨ P204 x ∨ P205 x
theorem flat_price_failure {x : ℕ→ℚ} {wf n₀ n₁ n₃ e : ℤ}
    (w : x 2=wf) (a : x 4=n₀) (b : x 5=n₁) (c : x 6=n₃) (d : x 7=e)
    (no : ¬B6412FlatH16Total.EncodedPass wf n₀ n₁ n₃ e) : FlatPriceFailure x := by
  by_contra h; apply no; unfold FlatPriceFailure at h; push_neg at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  unfold P200 at h₁; unfold P201 at h₂; unfold P202 at h₃; unfold P203 at h₄; unfold P204 at h₅; unfold P205 at h₆
  rw [a,b,c,d] at h₁; rw [w,a,b,c,d] at h₂ h₃ h₄ h₅ h₆
  refine ⟨(Int.cast_nonneg_iff (R := ℚ)).mp (by push_cast; linarith only [h₁]), (Int.cast_nonneg_iff (R := ℚ)).mp (by push_cast; linarith only [h₂]), ?_⟩
  intro q hq upper; apply (Int.cast_pos (R := ℚ)).mp
  rcases hq with rfl|rfl <;> cases upper <;> norm_num [B6412FlatH16Total.encodedMargin] <;> push_cast <;> linarith only [h₃,h₄,h₅,h₆]
def P100 (x : ℕ→ℚ) : Prop := (-1)*x 1≤0
def P101 (x : ℕ→ℚ) : Prop := -5542191 + (1)*x 2≤0
def P106 (x : ℕ→ℚ) : Prop := -5518542 + (1)*x 2 + (-2)*x 6≤0
theorem exclude_rows (x : ℕ→ℚ) (_hx : x 0=1) (source : NativeRows x)
    (r100 : P100 x) (r101 : P101 x) (r106 : P106 x)
    (rows0 : PriceFailure x) (rows1 : CompanionUpper x) (rows2 : PolarLower x)
    (rows3 : FlatPriceFailure x) : False := by
  have h0 := source.row0; have h1 := source.row1; have h2 := source.row2; have h3 := source.row3
  have h4 := source.row4; have h5 := source.row5; have h6 := source.row6; have h7 := source.row7
  have h8 := source.row8; have h9 := source.row9; have h10 := source.row10; have h11 := source.row11
  have h12 := source.row12
  unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate3 at h3
  unfold Predicate4 at h4; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate7 at h7
  unfold Predicate8 at h8; unfold Predicate9 at h9; unfold Predicate10 at h10; unfold Predicate11 at h11
  unfold Predicate12 at h12; unfold P100 at r100; unfold P101 at r101; unfold P106 at r106
  unfold CompanionUpper Predicate14 Predicate17 at rows1
  unfold PolarLower Predicate15 Predicate16 at rows2
  rcases rows0 with f0|f0|f0|f0|f0|f0
  · unfold Predicate13 at f0
    rcases rows3 with f3|f3|f3|f3|f3|f3
    · unfold P200 at f3; rcases rows1 with f1|f1 <;> rcases rows2 with f2|f2 <;> linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,r100,r101,r106,f0,f1,f2,f3]
    · unfold P201 at f3; rcases rows1 with f1|f1 <;> rcases rows2 with f2|f2 <;> linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,r100,r101,r106,f0,f1,f2,f3]
    · unfold P202 at f3; rcases rows1 with f1|f1 <;> rcases rows2 with f2|f2 <;> linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,r100,r101,r106,f0,f1,f2,f3]
    · unfold P203 at f3; rcases rows1 with f1|f1 <;> rcases rows2 with f2|f2 <;> linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,r100,r101,r106,f0,f1,f2,f3]
    · unfold P204 at f3; rcases rows1 with f1|f1 <;> rcases rows2 with f2|f2 <;> linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,r100,r101,r106,f0,f1,f2,f3]
    · unfold P205 at f3; rcases rows1 with f1|f1 <;> rcases rows2 with f2|f2 <;> linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,r100,r101,r106,f0,f1,f2,f3]
  · unfold Predicate18 at f0
    rcases rows3 with f3|f3|f3|f3|f3|f3
    · unfold P200 at f3; rcases rows1 with f1|f1 <;> rcases rows2 with f2|f2 <;> linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,r100,r101,r106,f0,f1,f2,f3]
    · unfold P201 at f3; rcases rows1 with f1|f1 <;> rcases rows2 with f2|f2 <;> linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,r100,r101,r106,f0,f1,f2,f3]
    · unfold P202 at f3; rcases rows1 with f1|f1 <;> rcases rows2 with f2|f2 <;> linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,r100,r101,r106,f0,f1,f2,f3]
    · unfold P203 at f3; rcases rows1 with f1|f1 <;> rcases rows2 with f2|f2 <;> linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,r100,r101,r106,f0,f1,f2,f3]
    · unfold P204 at f3; rcases rows1 with f1|f1 <;> rcases rows2 with f2|f2 <;> linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,r100,r101,r106,f0,f1,f2,f3]
    · unfold P205 at f3; rcases rows1 with f1|f1 <;> rcases rows2 with f2|f2 <;> linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,r100,r101,r106,f0,f1,f2,f3]
  · unfold Predicate19 at f0
    rcases rows3 with f3|f3|f3|f3|f3|f3
    · unfold P200 at f3; rcases rows1 with f1|f1 <;> rcases rows2 with f2|f2 <;> linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,r100,r101,r106,f0,f1,f2,f3]
    · unfold P201 at f3; rcases rows1 with f1|f1 <;> rcases rows2 with f2|f2 <;> linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,r100,r101,r106,f0,f1,f2,f3]
    · unfold P202 at f3; rcases rows1 with f1|f1 <;> rcases rows2 with f2|f2 <;> linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,r100,r101,r106,f0,f1,f2,f3]
    · unfold P203 at f3; rcases rows1 with f1|f1 <;> rcases rows2 with f2|f2 <;> linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,r100,r101,r106,f0,f1,f2,f3]
    · unfold P204 at f3; rcases rows1 with f1|f1 <;> rcases rows2 with f2|f2 <;> linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,r100,r101,r106,f0,f1,f2,f3]
    · unfold P205 at f3; rcases rows1 with f1|f1 <;> rcases rows2 with f2|f2 <;> linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,r100,r101,r106,f0,f1,f2,f3]
  · unfold Predicate20 at f0
    rcases rows3 with f3|f3|f3|f3|f3|f3
    · unfold P200 at f3; rcases rows1 with f1|f1 <;> rcases rows2 with f2|f2 <;> linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,r100,r101,r106,f0,f1,f2,f3]
    · unfold P201 at f3; rcases rows1 with f1|f1 <;> rcases rows2 with f2|f2 <;> linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,r100,r101,r106,f0,f1,f2,f3]
    · unfold P202 at f3; rcases rows1 with f1|f1 <;> rcases rows2 with f2|f2 <;> linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,r100,r101,r106,f0,f1,f2,f3]
    · unfold P203 at f3; rcases rows1 with f1|f1 <;> rcases rows2 with f2|f2 <;> linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,r100,r101,r106,f0,f1,f2,f3]
    · unfold P204 at f3; rcases rows1 with f1|f1 <;> rcases rows2 with f2|f2 <;> linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,r100,r101,r106,f0,f1,f2,f3]
    · unfold P205 at f3; rcases rows1 with f1|f1 <;> rcases rows2 with f2|f2 <;> linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,r100,r101,r106,f0,f1,f2,f3]
  · unfold Predicate21 at f0
    rcases rows3 with f3|f3|f3|f3|f3|f3
    · unfold P200 at f3; rcases rows1 with f1|f1 <;> rcases rows2 with f2|f2 <;> linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,r100,r101,r106,f0,f1,f2,f3]
    · unfold P201 at f3; rcases rows1 with f1|f1 <;> rcases rows2 with f2|f2 <;> linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,r100,r101,r106,f0,f1,f2,f3]
    · unfold P202 at f3; rcases rows1 with f1|f1 <;> rcases rows2 with f2|f2 <;> linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,r100,r101,r106,f0,f1,f2,f3]
    · unfold P203 at f3; rcases rows1 with f1|f1 <;> rcases rows2 with f2|f2 <;> linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,r100,r101,r106,f0,f1,f2,f3]
    · unfold P204 at f3; rcases rows1 with f1|f1 <;> rcases rows2 with f2|f2 <;> linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,r100,r101,r106,f0,f1,f2,f3]
    · unfold P205 at f3; rcases rows1 with f1|f1 <;> rcases rows2 with f2|f2 <;> linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,r100,r101,r106,f0,f1,f2,f3]
  · unfold Predicate22 at f0
    rcases rows3 with f3|f3|f3|f3|f3|f3
    · unfold P200 at f3; rcases rows1 with f1|f1 <;> rcases rows2 with f2|f2 <;> linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,r100,r101,r106,f0,f1,f2,f3]
    · unfold P201 at f3; rcases rows1 with f1|f1 <;> rcases rows2 with f2|f2 <;> linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,r100,r101,r106,f0,f1,f2,f3]
    · unfold P202 at f3; rcases rows1 with f1|f1 <;> rcases rows2 with f2|f2 <;> linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,r100,r101,r106,f0,f1,f2,f3]
    · unfold P203 at f3; rcases rows1 with f1|f1 <;> rcases rows2 with f2|f2 <;> linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,r100,r101,r106,f0,f1,f2,f3]
    · unfold P204 at f3; rcases rows1 with f1|f1 <;> rcases rows2 with f2|f2 <;> linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,r100,r101,r106,f0,f1,f2,f3]
    · unfold P205 at f3; rcases rows1 with f1|f1 <;> rcases rows2 with f2|f2 <;> linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,r100,r101,r106,f0,f1,f2,f3]
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.flatWronskianNative6412
