import ProximityPrize.SubmissionBinaryLower.H16FlatFailure6412
import ProximityPrize.SubmissionBinaryLower.BetaKernelAlphaDiscriminantRows6412
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 2600000
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.flatWronskianNative6412
def Predicate0 (x : ℕ → ℚ) : Prop := ((x 4) ≥ (0 : ℚ))
def Predicate1 (x : ℕ → ℚ) : Prop := ((x 6) ≥ (0 : ℚ))
def Predicate2 (x : ℕ → ℚ) : Prop := ((x 7) ≥ (0 : ℚ))
def Predicate3 (x : ℕ → ℚ) : Prop := (((x 7) + ((3 : ℚ) * (x 6))) ≤ (59538 : ℚ))
def Predicate4 (x : ℕ → ℚ) : Prop := ((x 2) = ((x 1) + (5242874 : ℚ)))
def Predicate5 (x : ℕ → ℚ) : Prop := ((x 3) = ((x 4) + (x 5)))
def Predicate6 (x : ℕ → ℚ) : Prop := (((x 1) + ((2 : ℚ) * (x 3))) < (416044 : ℚ))
def Predicate7 (x : ℕ → ℚ) : Prop := ((x 10) ≥ (0 : ℚ))
def Predicate8 (x : ℕ → ℚ) : Prop := ((x 11) ≥ (0 : ℚ))
def Predicate9 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 11)) + (x 10) + (3 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
def Predicate10 (x : ℕ → ℚ) : Prop := (((x 8) + (x 10) + (5 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
def Predicate11 (x : ℕ → ℚ) : Prop := ((0 : ℚ) ≤ (x 5))
def Predicate12 (x : ℕ → ℚ) : Prop := (((2097152 : ℚ) + (x 11) + ((2 : ℚ) * (x 6))) ≤ (((2 : ℚ) * (x 9)) + ((2 : ℚ) * (x 8)) + ((8 : ℚ) * (x 3))))
def Predicate13 (x : ℕ → ℚ) : Prop := ((((((128384915 : ℚ) + ((-(510 : ℚ)) * (x 4))) + ((-(510 : ℚ)) * (x 5))) + ((9998 : ℚ) * (x 6))) + ((-(510 : ℚ)) * (x 7))) < (0 : ℚ))
def Predicate14 (x : ℕ → ℚ) : Prop := ((x 9) ≤ ((x 11) + (x 1) + (-4 : ℚ)))
def Predicate15 (x : ℕ → ℚ) : Prop := 2097158+16*x 6-2*x 1+4*x 11-4*x 8-12*x 3≤x 8
def Predicate16 (x : ℕ → ℚ) : Prop := 2097158+16*x 6-2*x 1+4*x 11-4*x 8-12*x 3≤x 9
def Predicate17 (x : ℕ → ℚ) : Prop := ((x 9) ≤ (((2 : ℚ) * (x 11)) + ((2 : ℚ) * (x 10)) + (-2 : ℚ)))
def Predicate18 (x : ℕ → ℚ) : Prop := (((((((133627790 : ℚ) + ((-(1 : ℚ)) * (x 2))) + ((-(510 : ℚ)) * (x 4))) + ((-(510 : ℚ)) * (x 5))) + ((9998 : ℚ) * (x 6))) + ((-(510 : ℚ)) * (x 7))) < (0 : ℚ))
def Predicate19 (x : ℕ → ℚ) : Prop := (((((((-(895132070070700634749576 : ℚ)) + ((162167949260908088 : ℚ) * (x 2))) + ((440982489967405162 : ℚ) * (x 4))) + ((220483474221740296 : ℚ) * (x 5))) + ((-(166971818988835070 : ℚ)) * (x 6))) + ((423029410150 : ℚ) * (x 7))) ≤ (0 : ℚ))
def Predicate20 (x : ℕ → ℚ) : Prop := (((((((-(895125403125149227013072 : ℚ)) + ((162167935268978936 : ℚ) * (x 2))) + ((440983051299254646 : ℚ) * (x 4))) + ((220484054578246922 : ℚ) * (x 5))) + ((-(166943122606248200 : ℚ)) * (x 6))) + ((1022409196480 : ℚ) * (x 7))) ≤ (0 : ℚ))
def Predicate21 (x : ℕ → ℚ) : Prop := (((((((-(1790264139376730329990034 : ℚ)) + ((324335898383282224 : ℚ) * (x 2))) + ((881964979558098078 : ℚ) * (x 4))) + ((440966948255131288 : ℚ) * (x 5))) + ((-(333943637835033766 : ℚ)) * (x 6))) + ((846058820300 : ℚ) * (x 7))) ≤ (0 : ℚ))
def Predicate22 (x : ℕ → ℚ) : Prop := (((((((-(1790250805485627514517026 : ℚ)) + ((324335870399423920 : ℚ) * (x 2))) + ((881966102221797046 : ℚ) * (x 4))) + ((440968108968144540 : ℚ) * (x 5))) + ((-(333886245069860026 : ℚ)) * (x 6))) + ((2044818392960 : ℚ) * (x 7))) ≤ (0 : ℚ))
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
def P200 (x : ℕ→ℚ) : Prop := ((((((94636654 : ℚ) + ((-(408 : ℚ)) * (x 4))) + ((-(408 : ℚ)) * (x 5))) + ((16480 : ℚ) * (x 6))) + ((-(408 : ℚ)) * (x 7))) < (0 : ℚ))
def P201 (x : ℕ→ℚ) : Prop := (((((((99879529 : ℚ) + ((-(1 : ℚ)) * (x 2))) + ((-(408 : ℚ)) * (x 4))) + ((-(408 : ℚ)) * (x 5))) + ((16480 : ℚ) * (x 6))) + ((-(408 : ℚ)) * (x 7))) < (0 : ℚ))
def P202 (x : ℕ→ℚ) : Prop := (((((((-(1344871214158798250380228 : ℚ)) + ((243040972187908877 : ℚ) * (x 2))) + ((675688060815631038 : ℚ) * (x 4))) + ((337836352765126964 : ℚ) * (x 5))) + ((-(23511719781025218 : ℚ)) * (x 6))) + ((505492237364 : ℚ) * (x 7))) ≤ (0 : ℚ))
def P203 (x : ℕ→ℚ) : Prop := (((((((-(1344867995772419020526017 : ℚ)) + ((243040961041700680 : ℚ) * (x 2))) + ((675688163908146008 : ℚ) * (x 4))) + ((337836471351941036 : ℚ) * (x 5))) + ((-(23480083844389616 : ℚ)) * (x 6))) + ((639572623136 : ℚ) * (x 7))) ≤ (0 : ℚ))
def P204 (x : ℕ→ℚ) : Prop := (((((((-(2689742427706933723712650 : ℚ)) + ((486081944265459257 : ℚ) * (x 2))) + ((1351376121324451474 : ℚ) * (x 4))) + ((675672705376852228 : ℚ) * (x 5))) + ((-(47023439551376426 : ℚ)) * (x 6))) + ((1010984474728 : ℚ) * (x 7))) ≤ (0 : ℚ))
def P205 (x : ℕ→ℚ) : Prop := (((((((-(2689735990934175264004228 : ℚ)) + ((486081921973042863 : ℚ) * (x 2))) + ((1351376327509481414 : ℚ) * (x 4))) + ((675672942550480372 : ℚ) * (x 5))) + ((-(46960167678105222 : ℚ)) * (x 6))) + ((1279145246272 : ℚ) * (x 7))) ≤ (0 : ℚ))
def FlatPriceFailure (x : ℕ→ℚ) : Prop := P200 x ∨ P201 x ∨ P202 x ∨ P203 x ∨ P204 x ∨ P205 x
private theorem lift_nonneg_flat_price_failure {a : ℤ} (h : (0:ℚ)≤a) : 0≤a := by exact_mod_cast h
theorem flat_price_failure {x : ℕ→ℚ} {wf n₀ n₁ n₃ e : ℤ}
    (w : x 2=wf) (a : x 4=n₀) (b : x 5=n₁) (c : x 6=n₃) (d : x 7=e)
    (no : ¬B6412FlatH16Total.EncodedPass wf n₀ n₁ n₃ e) : FlatPriceFailure x := by
  by_contra h
  apply no
  unfold FlatPriceFailure at h
  push_neg at h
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
private theorem cut0 (x : ℕ→ℚ) (h0 : Predicate1 x) (h1 : Predicate10 x) (h2 : Predicate12 x) (h3 : Predicate13 x) (h4 : Predicate14 x) (h5 : Predicate3 x) (h6 : Predicate5 x) (h7 : Predicate6 x) (h8 : Predicate7 x) (h9 : Predicate9 x) : False := by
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
private theorem cut1 (x : ℕ→ℚ) (h0 : Predicate1 x) (h1 : Predicate10 x) (h2 : Predicate12 x) (h3 : Predicate13 x) (h4 : Predicate17 x) (h5 : Predicate3 x) (h6 : Predicate5 x) (h7 : Predicate6 x) (h8 : Predicate8 x) (h9 : Predicate9 x) : False := by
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
private theorem cut2 (x : ℕ→ℚ) (h0 : P200 x) (h1 : Predicate1 x) (h2 : Predicate10 x) (h3 : Predicate12 x) (h4 : Predicate14 x) (h5 : Predicate3 x) (h6 : Predicate5 x) (h7 : Predicate6 x) (h8 : Predicate7 x) (h9 : Predicate9 x) : False := by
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
private theorem cut3 (x : ℕ→ℚ) (h0 : Predicate1 x) (h1 : Predicate10 x) (h2 : Predicate12 x) (h3 : Predicate14 x) (h4 : Predicate18 x) (h5 : Predicate3 x) (h6 : Predicate4 x) (h7 : Predicate5 x) (h8 : Predicate6 x) (h9 : Predicate7 x) (h10 : Predicate9 x) : False := by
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
private theorem cut4 (x : ℕ→ℚ) (h0 : Predicate1 x) (h1 : Predicate10 x) (h2 : Predicate12 x) (h3 : Predicate17 x) (h4 : Predicate18 x) (h5 : Predicate3 x) (h6 : Predicate4 x) (h7 : Predicate5 x) (h8 : Predicate6 x) (h9 : Predicate8 x) (h10 : Predicate9 x) : False := by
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
private theorem cut5 (x : ℕ→ℚ) (h0 : P201 x) (h1 : Predicate0 x) (h2 : Predicate1 x) (h3 : Predicate10 x) (h4 : Predicate12 x) (h5 : Predicate14 x) (h6 : Predicate19 x) (h7 : Predicate3 x) (h8 : Predicate4 x) (h9 : Predicate6 x) (h10 : Predicate7 x) (h11 : Predicate9 x) : False := by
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
private theorem cut6 (x : ℕ→ℚ) (h0 : P101 x) (h1 : P202 x) (h2 : Predicate0 x) (h3 : Predicate10 x) (h4 : Predicate12 x) (h5 : Predicate14 x) (h6 : Predicate19 x) (h7 : Predicate2 x) (h8 : Predicate4 x) (h9 : Predicate5 x) (h10 : Predicate7 x) (h11 : Predicate9 x) : False := by
  unfold P101 at h0
  unfold P202 at h1
  unfold Predicate0 at h2
  unfold Predicate10 at h3
  unfold Predicate12 at h4
  unfold Predicate14 at h5
  unfold Predicate19 at h6
  unfold Predicate2 at h7
  unfold Predicate4 at h8
  unfold Predicate5 at h9
  unfold Predicate7 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
private theorem cut7 (x : ℕ→ℚ) (h0 : P101 x) (h1 : P203 x) (h2 : Predicate0 x) (h3 : Predicate10 x) (h4 : Predicate12 x) (h5 : Predicate14 x) (h6 : Predicate19 x) (h7 : Predicate2 x) (h8 : Predicate4 x) (h9 : Predicate5 x) (h10 : Predicate7 x) (h11 : Predicate9 x) : False := by
  unfold P101 at h0
  unfold P203 at h1
  unfold Predicate0 at h2
  unfold Predicate10 at h3
  unfold Predicate12 at h4
  unfold Predicate14 at h5
  unfold Predicate19 at h6
  unfold Predicate2 at h7
  unfold Predicate4 at h8
  unfold Predicate5 at h9
  unfold Predicate7 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
private theorem cut8 (x : ℕ→ℚ) (h0 : P204 x) (h1 : Predicate0 x) (h2 : Predicate1 x) (h3 : Predicate10 x) (h4 : Predicate11 x) (h5 : Predicate12 x) (h6 : Predicate14 x) (h7 : Predicate2 x) (h8 : Predicate4 x) (h9 : Predicate5 x) (h10 : Predicate7 x) (h11 : Predicate9 x) : False := by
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
private theorem cut9 (x : ℕ→ℚ) (h0 : P101 x) (h1 : P205 x) (h2 : Predicate0 x) (h3 : Predicate10 x) (h4 : Predicate12 x) (h5 : Predicate14 x) (h6 : Predicate19 x) (h7 : Predicate2 x) (h8 : Predicate4 x) (h9 : Predicate5 x) (h10 : Predicate7 x) (h11 : Predicate9 x) : False := by
  unfold P101 at h0
  unfold P205 at h1
  unfold Predicate0 at h2
  unfold Predicate10 at h3
  unfold Predicate12 at h4
  unfold Predicate14 at h5
  unfold Predicate19 at h6
  unfold Predicate2 at h7
  unfold Predicate4 at h8
  unfold Predicate5 at h9
  unfold Predicate7 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
private theorem cut10 (x : ℕ→ℚ) (h0 : P200 x) (h1 : Predicate0 x) (h2 : Predicate1 x) (h3 : Predicate10 x) (h4 : Predicate12 x) (h5 : Predicate15 x) (h6 : Predicate17 x) (h7 : Predicate19 x) (h8 : Predicate3 x) (h9 : Predicate4 x) (h10 : Predicate6 x) (h11 : Predicate9 x) : False := by
  unfold P200 at h0
  unfold Predicate0 at h1
  unfold Predicate1 at h2
  unfold Predicate10 at h3
  unfold Predicate12 at h4
  unfold Predicate15 at h5
  unfold Predicate17 at h6
  unfold Predicate19 at h7
  unfold Predicate3 at h8
  unfold Predicate4 at h9
  unfold Predicate6 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
private theorem cut11 (x : ℕ→ℚ) (h0 : P201 x) (h1 : Predicate0 x) (h2 : Predicate1 x) (h3 : Predicate10 x) (h4 : Predicate12 x) (h5 : Predicate15 x) (h6 : Predicate17 x) (h7 : Predicate19 x) (h8 : Predicate3 x) (h9 : Predicate4 x) (h10 : Predicate6 x) (h11 : Predicate9 x) : False := by
  unfold P201 at h0
  unfold Predicate0 at h1
  unfold Predicate1 at h2
  unfold Predicate10 at h3
  unfold Predicate12 at h4
  unfold Predicate15 at h5
  unfold Predicate17 at h6
  unfold Predicate19 at h7
  unfold Predicate3 at h8
  unfold Predicate4 at h9
  unfold Predicate6 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
private theorem cut12 (x : ℕ→ℚ) (h0 : P101 x) (h1 : Predicate0 x) (h2 : Predicate10 x) (h3 : Predicate12 x) (h4 : Predicate15 x) (h5 : Predicate17 x) (h6 : Predicate19 x) (h7 : Predicate2 x) (h8 : Predicate4 x) (h9 : Predicate5 x) (h10 : Predicate7 x) (h11 : Predicate9 x) : False := by
  unfold P101 at h0
  unfold Predicate0 at h1
  unfold Predicate10 at h2
  unfold Predicate12 at h3
  unfold Predicate15 at h4
  unfold Predicate17 at h5
  unfold Predicate19 at h6
  unfold Predicate2 at h7
  unfold Predicate4 at h8
  unfold Predicate5 at h9
  unfold Predicate7 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
private theorem cut13 (x : ℕ→ℚ) (h0 : P200 x) (h1 : Predicate1 x) (h2 : Predicate10 x) (h3 : Predicate12 x) (h4 : Predicate17 x) (h5 : Predicate3 x) (h6 : Predicate5 x) (h7 : Predicate6 x) (h8 : Predicate8 x) (h9 : Predicate9 x) : False := by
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
private theorem cut14 (x : ℕ→ℚ) (h0 : P201 x) (h1 : Predicate0 x) (h2 : Predicate1 x) (h3 : Predicate10 x) (h4 : Predicate12 x) (h5 : Predicate17 x) (h6 : Predicate19 x) (h7 : Predicate3 x) (h8 : Predicate4 x) (h9 : Predicate6 x) (h10 : Predicate8 x) (h11 : Predicate9 x) : False := by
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
private theorem cut15 (x : ℕ→ℚ) (h0 : P101 x) (h1 : Predicate0 x) (h2 : Predicate10 x) (h3 : Predicate12 x) (h4 : Predicate16 x) (h5 : Predicate17 x) (h6 : Predicate19 x) (h7 : Predicate2 x) (h8 : Predicate4 x) (h9 : Predicate5 x) (h10 : Predicate7 x) (h11 : Predicate9 x) : False := by
  unfold P101 at h0
  unfold Predicate0 at h1
  unfold Predicate10 at h2
  unfold Predicate12 at h3
  unfold Predicate16 at h4
  unfold Predicate17 at h5
  unfold Predicate19 at h6
  unfold Predicate2 at h7
  unfold Predicate4 at h8
  unfold Predicate5 at h9
  unfold Predicate7 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
private theorem cut16 (x : ℕ→ℚ) (h0 : P201 x) (h1 : Predicate0 x) (h2 : Predicate1 x) (h3 : Predicate10 x) (h4 : Predicate12 x) (h5 : Predicate14 x) (h6 : Predicate20 x) (h7 : Predicate3 x) (h8 : Predicate4 x) (h9 : Predicate6 x) (h10 : Predicate7 x) (h11 : Predicate9 x) : False := by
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
private theorem cut17 (x : ℕ→ℚ) (h0 : P101 x) (h1 : P202 x) (h2 : Predicate0 x) (h3 : Predicate10 x) (h4 : Predicate12 x) (h5 : Predicate14 x) (h6 : Predicate2 x) (h7 : Predicate20 x) (h8 : Predicate4 x) (h9 : Predicate5 x) (h10 : Predicate7 x) (h11 : Predicate9 x) : False := by
  unfold P101 at h0
  unfold P202 at h1
  unfold Predicate0 at h2
  unfold Predicate10 at h3
  unfold Predicate12 at h4
  unfold Predicate14 at h5
  unfold Predicate2 at h6
  unfold Predicate20 at h7
  unfold Predicate4 at h8
  unfold Predicate5 at h9
  unfold Predicate7 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
private theorem cut18 (x : ℕ→ℚ) (h0 : P203 x) (h1 : Predicate0 x) (h2 : Predicate1 x) (h3 : Predicate10 x) (h4 : Predicate11 x) (h5 : Predicate12 x) (h6 : Predicate14 x) (h7 : Predicate2 x) (h8 : Predicate4 x) (h9 : Predicate5 x) (h10 : Predicate7 x) (h11 : Predicate9 x) : False := by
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
private theorem cut19 (x : ℕ→ℚ) (h0 : P101 x) (h1 : P205 x) (h2 : Predicate0 x) (h3 : Predicate10 x) (h4 : Predicate12 x) (h5 : Predicate14 x) (h6 : Predicate2 x) (h7 : Predicate20 x) (h8 : Predicate4 x) (h9 : Predicate5 x) (h10 : Predicate7 x) (h11 : Predicate9 x) : False := by
  unfold P101 at h0
  unfold P205 at h1
  unfold Predicate0 at h2
  unfold Predicate10 at h3
  unfold Predicate12 at h4
  unfold Predicate14 at h5
  unfold Predicate2 at h6
  unfold Predicate20 at h7
  unfold Predicate4 at h8
  unfold Predicate5 at h9
  unfold Predicate7 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
private theorem cut20 (x : ℕ→ℚ) (h0 : P201 x) (h1 : Predicate0 x) (h2 : Predicate1 x) (h3 : Predicate10 x) (h4 : Predicate12 x) (h5 : Predicate15 x) (h6 : Predicate17 x) (h7 : Predicate20 x) (h8 : Predicate3 x) (h9 : Predicate4 x) (h10 : Predicate6 x) (h11 : Predicate9 x) : False := by
  unfold P201 at h0
  unfold Predicate0 at h1
  unfold Predicate1 at h2
  unfold Predicate10 at h3
  unfold Predicate12 at h4
  unfold Predicate15 at h5
  unfold Predicate17 at h6
  unfold Predicate20 at h7
  unfold Predicate3 at h8
  unfold Predicate4 at h9
  unfold Predicate6 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
private theorem cut21 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate10 x) (h3 : Predicate11 x) (h4 : Predicate12 x) (h5 : Predicate15 x) (h6 : Predicate17 x) (h7 : Predicate2 x) (h8 : Predicate20 x) (h9 : Predicate4 x) (h10 : Predicate5 x) (h11 : Predicate7 x) : False := by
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
private theorem cut22 (x : ℕ→ℚ) (h0 : P101 x) (h1 : Predicate0 x) (h2 : Predicate10 x) (h3 : Predicate12 x) (h4 : Predicate16 x) (h5 : Predicate17 x) (h6 : Predicate2 x) (h7 : Predicate20 x) (h8 : Predicate4 x) (h9 : Predicate5 x) (h10 : Predicate7 x) (h11 : Predicate9 x) : False := by
  unfold P101 at h0
  unfold Predicate0 at h1
  unfold Predicate10 at h2
  unfold Predicate12 at h3
  unfold Predicate16 at h4
  unfold Predicate17 at h5
  unfold Predicate2 at h6
  unfold Predicate20 at h7
  unfold Predicate4 at h8
  unfold Predicate5 at h9
  unfold Predicate7 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
private theorem cut23 (x : ℕ→ℚ) (h0 : P201 x) (h1 : Predicate0 x) (h2 : Predicate1 x) (h3 : Predicate10 x) (h4 : Predicate12 x) (h5 : Predicate14 x) (h6 : Predicate21 x) (h7 : Predicate3 x) (h8 : Predicate4 x) (h9 : Predicate6 x) (h10 : Predicate7 x) (h11 : Predicate9 x) : False := by
  unfold P201 at h0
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
private theorem cut24 (x : ℕ→ℚ) (h0 : P101 x) (h1 : P202 x) (h2 : Predicate0 x) (h3 : Predicate10 x) (h4 : Predicate12 x) (h5 : Predicate14 x) (h6 : Predicate2 x) (h7 : Predicate21 x) (h8 : Predicate4 x) (h9 : Predicate5 x) (h10 : Predicate7 x) (h11 : Predicate9 x) : False := by
  unfold P101 at h0
  unfold P202 at h1
  unfold Predicate0 at h2
  unfold Predicate10 at h3
  unfold Predicate12 at h4
  unfold Predicate14 at h5
  unfold Predicate2 at h6
  unfold Predicate21 at h7
  unfold Predicate4 at h8
  unfold Predicate5 at h9
  unfold Predicate7 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
private theorem cut25 (x : ℕ→ℚ) (h0 : P205 x) (h1 : Predicate0 x) (h2 : Predicate1 x) (h3 : Predicate10 x) (h4 : Predicate11 x) (h5 : Predicate12 x) (h6 : Predicate14 x) (h7 : Predicate2 x) (h8 : Predicate4 x) (h9 : Predicate5 x) (h10 : Predicate7 x) (h11 : Predicate9 x) : False := by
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
private theorem cut26 (x : ℕ→ℚ) (h0 : P201 x) (h1 : Predicate0 x) (h2 : Predicate1 x) (h3 : Predicate10 x) (h4 : Predicate12 x) (h5 : Predicate17 x) (h6 : Predicate21 x) (h7 : Predicate3 x) (h8 : Predicate4 x) (h9 : Predicate5 x) (h10 : Predicate8 x) (h11 : Predicate9 x) : False := by
  unfold P201 at h0
  unfold Predicate0 at h1
  unfold Predicate1 at h2
  unfold Predicate10 at h3
  unfold Predicate12 at h4
  unfold Predicate17 at h5
  unfold Predicate21 at h6
  unfold Predicate3 at h7
  unfold Predicate4 at h8
  unfold Predicate5 at h9
  unfold Predicate8 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
private theorem cut27 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate10 x) (h3 : Predicate11 x) (h4 : Predicate12 x) (h5 : Predicate15 x) (h6 : Predicate17 x) (h7 : Predicate2 x) (h8 : Predicate21 x) (h9 : Predicate4 x) (h10 : Predicate5 x) (h11 : Predicate7 x) : False := by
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
private theorem cut28 (x : ℕ→ℚ) (h0 : P101 x) (h1 : Predicate0 x) (h2 : Predicate10 x) (h3 : Predicate12 x) (h4 : Predicate16 x) (h5 : Predicate17 x) (h6 : Predicate2 x) (h7 : Predicate21 x) (h8 : Predicate4 x) (h9 : Predicate5 x) (h10 : Predicate7 x) (h11 : Predicate9 x) : False := by
  unfold P101 at h0
  unfold Predicate0 at h1
  unfold Predicate10 at h2
  unfold Predicate12 at h3
  unfold Predicate16 at h4
  unfold Predicate17 at h5
  unfold Predicate2 at h6
  unfold Predicate21 at h7
  unfold Predicate4 at h8
  unfold Predicate5 at h9
  unfold Predicate7 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
private theorem cut29 (x : ℕ→ℚ) (h0 : P101 x) (h1 : P201 x) (h2 : Predicate0 x) (h3 : Predicate10 x) (h4 : Predicate12 x) (h5 : Predicate14 x) (h6 : Predicate15 x) (h7 : Predicate22 x) (h8 : Predicate3 x) (h9 : Predicate4 x) (h10 : Predicate5 x) (h11 : Predicate7 x) : False := by
  unfold P101 at h0
  unfold P201 at h1
  unfold Predicate0 at h2
  unfold Predicate10 at h3
  unfold Predicate12 at h4
  unfold Predicate14 at h5
  unfold Predicate15 at h6
  unfold Predicate22 at h7
  unfold Predicate3 at h8
  unfold Predicate4 at h9
  unfold Predicate5 at h10
  unfold Predicate7 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
private theorem cut30 (x : ℕ→ℚ) (h0 : P202 x) (h1 : Predicate0 x) (h2 : Predicate1 x) (h3 : Predicate10 x) (h4 : Predicate11 x) (h5 : Predicate12 x) (h6 : Predicate14 x) (h7 : Predicate2 x) (h8 : Predicate4 x) (h9 : Predicate5 x) (h10 : Predicate7 x) (h11 : Predicate9 x) : False := by
  unfold P202 at h0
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
private theorem cut31 (x : ℕ→ℚ) (h0 : P201 x) (h1 : Predicate0 x) (h2 : Predicate1 x) (h3 : Predicate10 x) (h4 : Predicate12 x) (h5 : Predicate14 x) (h6 : Predicate22 x) (h7 : Predicate3 x) (h8 : Predicate4 x) (h9 : Predicate6 x) (h10 : Predicate7 x) (h11 : Predicate9 x) : False := by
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
private theorem cut32 (x : ℕ→ℚ) (h0 : P201 x) (h1 : Predicate0 x) (h2 : Predicate1 x) (h3 : Predicate10 x) (h4 : Predicate12 x) (h5 : Predicate17 x) (h6 : Predicate22 x) (h7 : Predicate3 x) (h8 : Predicate4 x) (h9 : Predicate5 x) (h10 : Predicate8 x) (h11 : Predicate9 x) : False := by
  unfold P201 at h0
  unfold Predicate0 at h1
  unfold Predicate1 at h2
  unfold Predicate10 at h3
  unfold Predicate12 at h4
  unfold Predicate17 at h5
  unfold Predicate22 at h6
  unfold Predicate3 at h7
  unfold Predicate4 at h8
  unfold Predicate5 at h9
  unfold Predicate8 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
private theorem cut33 (x : ℕ→ℚ) (h0 : P101 x) (h1 : Predicate0 x) (h2 : Predicate10 x) (h3 : Predicate12 x) (h4 : Predicate15 x) (h5 : Predicate17 x) (h6 : Predicate2 x) (h7 : Predicate22 x) (h8 : Predicate4 x) (h9 : Predicate5 x) (h10 : Predicate7 x) (h11 : Predicate9 x) : False := by
  unfold P101 at h0
  unfold Predicate0 at h1
  unfold Predicate10 at h2
  unfold Predicate12 at h3
  unfold Predicate15 at h4
  unfold Predicate17 at h5
  unfold Predicate2 at h6
  unfold Predicate22 at h7
  unfold Predicate4 at h8
  unfold Predicate5 at h9
  unfold Predicate7 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
private theorem cut34 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate10 x) (h2 : Predicate11 x) (h3 : Predicate12 x) (h4 : Predicate16 x) (h5 : Predicate17 x) (h6 : Predicate2 x) (h7 : Predicate22 x) (h8 : Predicate4 x) (h9 : Predicate5 x) (h10 : Predicate7 x) (h11 : Predicate9 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate10 at h1
  unfold Predicate11 at h2
  unfold Predicate12 at h3
  unfold Predicate16 at h4
  unfold Predicate17 at h5
  unfold Predicate2 at h6
  unfold Predicate22 at h7
  unfold Predicate4 at h8
  unfold Predicate5 at h9
  unfold Predicate7 at h10
  unfold Predicate9 at h11
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
theorem exclude_rows (x : ℕ→ℚ) (source : NativeRows x) (r100 : P100 x) (r101 : P101 x) (r106 : P106 x)
    (f0 : PriceFailure x) (f1 : CompanionUpper x) (f2 : PolarLower x) (f3 : FlatPriceFailure x)  : False := by
  rcases f0 with f0c|f0c|f0c|f0c|f0c|f0c <;> rcases f1 with f1c|f1c <;> rcases f2 with f2c|f2c <;> rcases f3 with f3c|f3c|f3c|f3c|f3c|f3c
  · exact cut0 x source.row1 source.row10 source.row12 f0c f1c source.row3 source.row5 source.row6 source.row7 source.row9
  · exact cut0 x source.row1 source.row10 source.row12 f0c f1c source.row3 source.row5 source.row6 source.row7 source.row9
  · exact cut0 x source.row1 source.row10 source.row12 f0c f1c source.row3 source.row5 source.row6 source.row7 source.row9
  · exact cut0 x source.row1 source.row10 source.row12 f0c f1c source.row3 source.row5 source.row6 source.row7 source.row9
  · exact cut0 x source.row1 source.row10 source.row12 f0c f1c source.row3 source.row5 source.row6 source.row7 source.row9
  · exact cut0 x source.row1 source.row10 source.row12 f0c f1c source.row3 source.row5 source.row6 source.row7 source.row9
  · exact cut0 x source.row1 source.row10 source.row12 f0c f1c source.row3 source.row5 source.row6 source.row7 source.row9
  · exact cut0 x source.row1 source.row10 source.row12 f0c f1c source.row3 source.row5 source.row6 source.row7 source.row9
  · exact cut0 x source.row1 source.row10 source.row12 f0c f1c source.row3 source.row5 source.row6 source.row7 source.row9
  · exact cut0 x source.row1 source.row10 source.row12 f0c f1c source.row3 source.row5 source.row6 source.row7 source.row9
  · exact cut0 x source.row1 source.row10 source.row12 f0c f1c source.row3 source.row5 source.row6 source.row7 source.row9
  · exact cut0 x source.row1 source.row10 source.row12 f0c f1c source.row3 source.row5 source.row6 source.row7 source.row9
  · exact cut1 x source.row1 source.row10 source.row12 f0c f1c source.row3 source.row5 source.row6 source.row8 source.row9
  · exact cut1 x source.row1 source.row10 source.row12 f0c f1c source.row3 source.row5 source.row6 source.row8 source.row9
  · exact cut1 x source.row1 source.row10 source.row12 f0c f1c source.row3 source.row5 source.row6 source.row8 source.row9
  · exact cut1 x source.row1 source.row10 source.row12 f0c f1c source.row3 source.row5 source.row6 source.row8 source.row9
  · exact cut1 x source.row1 source.row10 source.row12 f0c f1c source.row3 source.row5 source.row6 source.row8 source.row9
  · exact cut1 x source.row1 source.row10 source.row12 f0c f1c source.row3 source.row5 source.row6 source.row8 source.row9
  · exact cut1 x source.row1 source.row10 source.row12 f0c f1c source.row3 source.row5 source.row6 source.row8 source.row9
  · exact cut1 x source.row1 source.row10 source.row12 f0c f1c source.row3 source.row5 source.row6 source.row8 source.row9
  · exact cut1 x source.row1 source.row10 source.row12 f0c f1c source.row3 source.row5 source.row6 source.row8 source.row9
  · exact cut1 x source.row1 source.row10 source.row12 f0c f1c source.row3 source.row5 source.row6 source.row8 source.row9
  · exact cut1 x source.row1 source.row10 source.row12 f0c f1c source.row3 source.row5 source.row6 source.row8 source.row9
  · exact cut1 x source.row1 source.row10 source.row12 f0c f1c source.row3 source.row5 source.row6 source.row8 source.row9
  · exact cut2 x f3c source.row1 source.row10 source.row12 f1c source.row3 source.row5 source.row6 source.row7 source.row9
  · exact cut3 x source.row1 source.row10 source.row12 f1c f0c source.row3 source.row4 source.row5 source.row6 source.row7 source.row9
  · exact cut3 x source.row1 source.row10 source.row12 f1c f0c source.row3 source.row4 source.row5 source.row6 source.row7 source.row9
  · exact cut3 x source.row1 source.row10 source.row12 f1c f0c source.row3 source.row4 source.row5 source.row6 source.row7 source.row9
  · exact cut3 x source.row1 source.row10 source.row12 f1c f0c source.row3 source.row4 source.row5 source.row6 source.row7 source.row9
  · exact cut3 x source.row1 source.row10 source.row12 f1c f0c source.row3 source.row4 source.row5 source.row6 source.row7 source.row9
  · exact cut2 x f3c source.row1 source.row10 source.row12 f1c source.row3 source.row5 source.row6 source.row7 source.row9
  · exact cut3 x source.row1 source.row10 source.row12 f1c f0c source.row3 source.row4 source.row5 source.row6 source.row7 source.row9
  · exact cut3 x source.row1 source.row10 source.row12 f1c f0c source.row3 source.row4 source.row5 source.row6 source.row7 source.row9
  · exact cut3 x source.row1 source.row10 source.row12 f1c f0c source.row3 source.row4 source.row5 source.row6 source.row7 source.row9
  · exact cut3 x source.row1 source.row10 source.row12 f1c f0c source.row3 source.row4 source.row5 source.row6 source.row7 source.row9
  · exact cut3 x source.row1 source.row10 source.row12 f1c f0c source.row3 source.row4 source.row5 source.row6 source.row7 source.row9
  · exact cut4 x source.row1 source.row10 source.row12 f1c f0c source.row3 source.row4 source.row5 source.row6 source.row8 source.row9
  · exact cut4 x source.row1 source.row10 source.row12 f1c f0c source.row3 source.row4 source.row5 source.row6 source.row8 source.row9
  · exact cut4 x source.row1 source.row10 source.row12 f1c f0c source.row3 source.row4 source.row5 source.row6 source.row8 source.row9
  · exact cut4 x source.row1 source.row10 source.row12 f1c f0c source.row3 source.row4 source.row5 source.row6 source.row8 source.row9
  · exact cut4 x source.row1 source.row10 source.row12 f1c f0c source.row3 source.row4 source.row5 source.row6 source.row8 source.row9
  · exact cut4 x source.row1 source.row10 source.row12 f1c f0c source.row3 source.row4 source.row5 source.row6 source.row8 source.row9
  · exact cut4 x source.row1 source.row10 source.row12 f1c f0c source.row3 source.row4 source.row5 source.row6 source.row8 source.row9
  · exact cut4 x source.row1 source.row10 source.row12 f1c f0c source.row3 source.row4 source.row5 source.row6 source.row8 source.row9
  · exact cut4 x source.row1 source.row10 source.row12 f1c f0c source.row3 source.row4 source.row5 source.row6 source.row8 source.row9
  · exact cut4 x source.row1 source.row10 source.row12 f1c f0c source.row3 source.row4 source.row5 source.row6 source.row8 source.row9
  · exact cut4 x source.row1 source.row10 source.row12 f1c f0c source.row3 source.row4 source.row5 source.row6 source.row8 source.row9
  · exact cut4 x source.row1 source.row10 source.row12 f1c f0c source.row3 source.row4 source.row5 source.row6 source.row8 source.row9
  · exact cut2 x f3c source.row1 source.row10 source.row12 f1c source.row3 source.row5 source.row6 source.row7 source.row9
  · exact cut5 x f3c source.row0 source.row1 source.row10 source.row12 f1c f0c source.row3 source.row4 source.row6 source.row7 source.row9
  · exact cut6 x r101 f3c source.row0 source.row10 source.row12 f1c f0c source.row2 source.row4 source.row5 source.row7 source.row9
  · exact cut7 x r101 f3c source.row0 source.row10 source.row12 f1c f0c source.row2 source.row4 source.row5 source.row7 source.row9
  · exact cut8 x f3c source.row0 source.row1 source.row10 source.row11 source.row12 f1c source.row2 source.row4 source.row5 source.row7 source.row9
  · exact cut9 x r101 f3c source.row0 source.row10 source.row12 f1c f0c source.row2 source.row4 source.row5 source.row7 source.row9
  · exact cut2 x f3c source.row1 source.row10 source.row12 f1c source.row3 source.row5 source.row6 source.row7 source.row9
  · exact cut5 x f3c source.row0 source.row1 source.row10 source.row12 f1c f0c source.row3 source.row4 source.row6 source.row7 source.row9
  · exact cut6 x r101 f3c source.row0 source.row10 source.row12 f1c f0c source.row2 source.row4 source.row5 source.row7 source.row9
  · exact cut7 x r101 f3c source.row0 source.row10 source.row12 f1c f0c source.row2 source.row4 source.row5 source.row7 source.row9
  · exact cut8 x f3c source.row0 source.row1 source.row10 source.row11 source.row12 f1c source.row2 source.row4 source.row5 source.row7 source.row9
  · exact cut9 x r101 f3c source.row0 source.row10 source.row12 f1c f0c source.row2 source.row4 source.row5 source.row7 source.row9
  · exact cut10 x f3c source.row0 source.row1 source.row10 source.row12 f2c f1c f0c source.row3 source.row4 source.row6 source.row9
  · exact cut11 x f3c source.row0 source.row1 source.row10 source.row12 f2c f1c f0c source.row3 source.row4 source.row6 source.row9
  · exact cut12 x r101 source.row0 source.row10 source.row12 f2c f1c f0c source.row2 source.row4 source.row5 source.row7 source.row9
  · exact cut12 x r101 source.row0 source.row10 source.row12 f2c f1c f0c source.row2 source.row4 source.row5 source.row7 source.row9
  · exact cut12 x r101 source.row0 source.row10 source.row12 f2c f1c f0c source.row2 source.row4 source.row5 source.row7 source.row9
  · exact cut12 x r101 source.row0 source.row10 source.row12 f2c f1c f0c source.row2 source.row4 source.row5 source.row7 source.row9
  · exact cut13 x f3c source.row1 source.row10 source.row12 f1c source.row3 source.row5 source.row6 source.row8 source.row9
  · exact cut14 x f3c source.row0 source.row1 source.row10 source.row12 f1c f0c source.row3 source.row4 source.row6 source.row8 source.row9
  · exact cut15 x r101 source.row0 source.row10 source.row12 f2c f1c f0c source.row2 source.row4 source.row5 source.row7 source.row9
  · exact cut15 x r101 source.row0 source.row10 source.row12 f2c f1c f0c source.row2 source.row4 source.row5 source.row7 source.row9
  · exact cut15 x r101 source.row0 source.row10 source.row12 f2c f1c f0c source.row2 source.row4 source.row5 source.row7 source.row9
  · exact cut15 x r101 source.row0 source.row10 source.row12 f2c f1c f0c source.row2 source.row4 source.row5 source.row7 source.row9
  · exact cut2 x f3c source.row1 source.row10 source.row12 f1c source.row3 source.row5 source.row6 source.row7 source.row9
  · exact cut16 x f3c source.row0 source.row1 source.row10 source.row12 f1c f0c source.row3 source.row4 source.row6 source.row7 source.row9
  · exact cut17 x r101 f3c source.row0 source.row10 source.row12 f1c source.row2 f0c source.row4 source.row5 source.row7 source.row9
  · exact cut18 x f3c source.row0 source.row1 source.row10 source.row11 source.row12 f1c source.row2 source.row4 source.row5 source.row7 source.row9
  · exact cut8 x f3c source.row0 source.row1 source.row10 source.row11 source.row12 f1c source.row2 source.row4 source.row5 source.row7 source.row9
  · exact cut19 x r101 f3c source.row0 source.row10 source.row12 f1c source.row2 f0c source.row4 source.row5 source.row7 source.row9
  · exact cut2 x f3c source.row1 source.row10 source.row12 f1c source.row3 source.row5 source.row6 source.row7 source.row9
  · exact cut16 x f3c source.row0 source.row1 source.row10 source.row12 f1c f0c source.row3 source.row4 source.row6 source.row7 source.row9
  · exact cut17 x r101 f3c source.row0 source.row10 source.row12 f1c source.row2 f0c source.row4 source.row5 source.row7 source.row9
  · exact cut18 x f3c source.row0 source.row1 source.row10 source.row11 source.row12 f1c source.row2 source.row4 source.row5 source.row7 source.row9
  · exact cut8 x f3c source.row0 source.row1 source.row10 source.row11 source.row12 f1c source.row2 source.row4 source.row5 source.row7 source.row9
  · exact cut19 x r101 f3c source.row0 source.row10 source.row12 f1c source.row2 f0c source.row4 source.row5 source.row7 source.row9
  · exact cut13 x f3c source.row1 source.row10 source.row12 f1c source.row3 source.row5 source.row6 source.row8 source.row9
  · exact cut20 x f3c source.row0 source.row1 source.row10 source.row12 f2c f1c f0c source.row3 source.row4 source.row6 source.row9
  · exact cut21 x source.row0 source.row1 source.row10 source.row11 source.row12 f2c f1c source.row2 f0c source.row4 source.row5 source.row7
  · exact cut21 x source.row0 source.row1 source.row10 source.row11 source.row12 f2c f1c source.row2 f0c source.row4 source.row5 source.row7
  · exact cut21 x source.row0 source.row1 source.row10 source.row11 source.row12 f2c f1c source.row2 f0c source.row4 source.row5 source.row7
  · exact cut21 x source.row0 source.row1 source.row10 source.row11 source.row12 f2c f1c source.row2 f0c source.row4 source.row5 source.row7
  · exact cut13 x f3c source.row1 source.row10 source.row12 f1c source.row3 source.row5 source.row6 source.row8 source.row9
  · exact cut22 x r101 source.row0 source.row10 source.row12 f2c f1c source.row2 f0c source.row4 source.row5 source.row7 source.row9
  · exact cut22 x r101 source.row0 source.row10 source.row12 f2c f1c source.row2 f0c source.row4 source.row5 source.row7 source.row9
  · exact cut22 x r101 source.row0 source.row10 source.row12 f2c f1c source.row2 f0c source.row4 source.row5 source.row7 source.row9
  · exact cut22 x r101 source.row0 source.row10 source.row12 f2c f1c source.row2 f0c source.row4 source.row5 source.row7 source.row9
  · exact cut22 x r101 source.row0 source.row10 source.row12 f2c f1c source.row2 f0c source.row4 source.row5 source.row7 source.row9
  · exact cut2 x f3c source.row1 source.row10 source.row12 f1c source.row3 source.row5 source.row6 source.row7 source.row9
  · exact cut23 x f3c source.row0 source.row1 source.row10 source.row12 f1c f0c source.row3 source.row4 source.row6 source.row7 source.row9
  · exact cut24 x r101 f3c source.row0 source.row10 source.row12 f1c source.row2 f0c source.row4 source.row5 source.row7 source.row9
  · exact cut18 x f3c source.row0 source.row1 source.row10 source.row11 source.row12 f1c source.row2 source.row4 source.row5 source.row7 source.row9
  · exact cut8 x f3c source.row0 source.row1 source.row10 source.row11 source.row12 f1c source.row2 source.row4 source.row5 source.row7 source.row9
  · exact cut25 x f3c source.row0 source.row1 source.row10 source.row11 source.row12 f1c source.row2 source.row4 source.row5 source.row7 source.row9
  · exact cut2 x f3c source.row1 source.row10 source.row12 f1c source.row3 source.row5 source.row6 source.row7 source.row9
  · exact cut23 x f3c source.row0 source.row1 source.row10 source.row12 f1c f0c source.row3 source.row4 source.row6 source.row7 source.row9
  · exact cut24 x r101 f3c source.row0 source.row10 source.row12 f1c source.row2 f0c source.row4 source.row5 source.row7 source.row9
  · exact cut18 x f3c source.row0 source.row1 source.row10 source.row11 source.row12 f1c source.row2 source.row4 source.row5 source.row7 source.row9
  · exact cut8 x f3c source.row0 source.row1 source.row10 source.row11 source.row12 f1c source.row2 source.row4 source.row5 source.row7 source.row9
  · exact cut25 x f3c source.row0 source.row1 source.row10 source.row11 source.row12 f1c source.row2 source.row4 source.row5 source.row7 source.row9
  · exact cut13 x f3c source.row1 source.row10 source.row12 f1c source.row3 source.row5 source.row6 source.row8 source.row9
  · exact cut26 x f3c source.row0 source.row1 source.row10 source.row12 f1c f0c source.row3 source.row4 source.row5 source.row8 source.row9
  · exact cut27 x source.row0 source.row1 source.row10 source.row11 source.row12 f2c f1c source.row2 f0c source.row4 source.row5 source.row7
  · exact cut27 x source.row0 source.row1 source.row10 source.row11 source.row12 f2c f1c source.row2 f0c source.row4 source.row5 source.row7
  · exact cut27 x source.row0 source.row1 source.row10 source.row11 source.row12 f2c f1c source.row2 f0c source.row4 source.row5 source.row7
  · exact cut27 x source.row0 source.row1 source.row10 source.row11 source.row12 f2c f1c source.row2 f0c source.row4 source.row5 source.row7
  · exact cut13 x f3c source.row1 source.row10 source.row12 f1c source.row3 source.row5 source.row6 source.row8 source.row9
  · exact cut26 x f3c source.row0 source.row1 source.row10 source.row12 f1c f0c source.row3 source.row4 source.row5 source.row8 source.row9
  · exact cut28 x r101 source.row0 source.row10 source.row12 f2c f1c source.row2 f0c source.row4 source.row5 source.row7 source.row9
  · exact cut28 x r101 source.row0 source.row10 source.row12 f2c f1c source.row2 f0c source.row4 source.row5 source.row7 source.row9
  · exact cut28 x r101 source.row0 source.row10 source.row12 f2c f1c source.row2 f0c source.row4 source.row5 source.row7 source.row9
  · exact cut28 x r101 source.row0 source.row10 source.row12 f2c f1c source.row2 f0c source.row4 source.row5 source.row7 source.row9
  · exact cut2 x f3c source.row1 source.row10 source.row12 f1c source.row3 source.row5 source.row6 source.row7 source.row9
  · exact cut29 x r101 f3c source.row0 source.row10 source.row12 f1c f2c f0c source.row3 source.row4 source.row5 source.row7
  · exact cut30 x f3c source.row0 source.row1 source.row10 source.row11 source.row12 f1c source.row2 source.row4 source.row5 source.row7 source.row9
  · exact cut18 x f3c source.row0 source.row1 source.row10 source.row11 source.row12 f1c source.row2 source.row4 source.row5 source.row7 source.row9
  · exact cut8 x f3c source.row0 source.row1 source.row10 source.row11 source.row12 f1c source.row2 source.row4 source.row5 source.row7 source.row9
  · exact cut25 x f3c source.row0 source.row1 source.row10 source.row11 source.row12 f1c source.row2 source.row4 source.row5 source.row7 source.row9
  · exact cut2 x f3c source.row1 source.row10 source.row12 f1c source.row3 source.row5 source.row6 source.row7 source.row9
  · exact cut31 x f3c source.row0 source.row1 source.row10 source.row12 f1c f0c source.row3 source.row4 source.row6 source.row7 source.row9
  · exact cut30 x f3c source.row0 source.row1 source.row10 source.row11 source.row12 f1c source.row2 source.row4 source.row5 source.row7 source.row9
  · exact cut18 x f3c source.row0 source.row1 source.row10 source.row11 source.row12 f1c source.row2 source.row4 source.row5 source.row7 source.row9
  · exact cut8 x f3c source.row0 source.row1 source.row10 source.row11 source.row12 f1c source.row2 source.row4 source.row5 source.row7 source.row9
  · exact cut25 x f3c source.row0 source.row1 source.row10 source.row11 source.row12 f1c source.row2 source.row4 source.row5 source.row7 source.row9
  · exact cut13 x f3c source.row1 source.row10 source.row12 f1c source.row3 source.row5 source.row6 source.row8 source.row9
  · exact cut32 x f3c source.row0 source.row1 source.row10 source.row12 f1c f0c source.row3 source.row4 source.row5 source.row8 source.row9
  · exact cut33 x r101 source.row0 source.row10 source.row12 f2c f1c source.row2 f0c source.row4 source.row5 source.row7 source.row9
  · exact cut33 x r101 source.row0 source.row10 source.row12 f2c f1c source.row2 f0c source.row4 source.row5 source.row7 source.row9
  · exact cut33 x r101 source.row0 source.row10 source.row12 f2c f1c source.row2 f0c source.row4 source.row5 source.row7 source.row9
  · exact cut33 x r101 source.row0 source.row10 source.row12 f2c f1c source.row2 f0c source.row4 source.row5 source.row7 source.row9
  · exact cut13 x f3c source.row1 source.row10 source.row12 f1c source.row3 source.row5 source.row6 source.row8 source.row9
  · exact cut32 x f3c source.row0 source.row1 source.row10 source.row12 f1c f0c source.row3 source.row4 source.row5 source.row8 source.row9
  · exact cut34 x source.row0 source.row10 source.row11 source.row12 f2c f1c source.row2 f0c source.row4 source.row5 source.row7 source.row9
  · exact cut34 x source.row0 source.row10 source.row11 source.row12 f2c f1c source.row2 f0c source.row4 source.row5 source.row7 source.row9
  · exact cut34 x source.row0 source.row10 source.row11 source.row12 f2c f1c source.row2 f0c source.row4 source.row5 source.row7 source.row9
  · exact cut34 x source.row0 source.row10 source.row11 source.row12 f2c f1c source.row2 f0c source.row4 source.row5 source.row7 source.row9

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.flatWronskianNative6412
