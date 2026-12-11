import ProximityPrize.SubmissionBinaryLower.H16FlatFailure6412
import ProximityPrize.SubmissionBinaryLower.BetaKernelAlphaDiscriminantRows6412
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 2600000
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.flatWronskianNative6412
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
def Predicate13 (x : ℕ → ℚ) : Prop := (((135452963 : ℚ) + ((-(510 : ℚ)) * (x 4)) + ((-(510 : ℚ)) * (x 5)) + ((9998 : ℚ) * (x 6)) + ((-(510 : ℚ)) * (x 7))) < (0 : ℚ))
def Predicate14 (x : ℕ → ℚ) : Prop := ((x 9) ≤ ((x 11) + (x 1) + (-4 : ℚ)))
def Predicate15 (x : ℕ→ℚ) : Prop := 2097158-2*x 1+4*x 11-4*x 8-12*x 3≤x 8
def Predicate16 (x : ℕ→ℚ) : Prop := 2097158-2*x 1+4*x 11-4*x 8-12*x 3≤x 9
def Predicate17 (x : ℕ → ℚ) : Prop := ((x 9) ≤ (((2 : ℚ) * (x 11)) + ((2 : ℚ) * (x 10)) + (-2 : ℚ)))
def Predicate18 (x : ℕ → ℚ) : Prop := (((140695838 : ℚ) + ((-(1 : ℚ)) * (x 2)) + ((-(510 : ℚ)) * (x 4)) + ((-(510 : ℚ)) * (x 5)) + ((9998 : ℚ) * (x 6)) + ((-(510 : ℚ)) * (x 7))) < (0 : ℚ))
def Predicate19 (x : ℕ → ℚ) : Prop := (((-(894668905320728047120792 : ℚ)) + ((162167949260908088 : ℚ) * (x 2)) + ((440982489967405162 : ℚ) * (x 4)) + ((220483474221740296 : ℚ) * (x 5)) + ((-(166971818988835070 : ℚ)) * (x 6)) + ((423029410150 : ℚ) * (x 7))) ≤ (0 : ℚ))
def Predicate20 (x : ℕ → ℚ) : Prop := (((-(894662139479549780448992 : ℚ)) + ((162167935268978936 : ℚ) * (x 2)) + ((440983051299254646 : ℚ) * (x 4)) + ((220484054578246922 : ℚ) * (x 5)) + ((-(166943122606248200 : ℚ)) * (x 6)) + ((1022409196480 : ℚ) * (x 7))) ≤ (0 : ℚ))
def Predicate21 (x : ℕ → ℚ) : Prop := (((-(1789337809877180816991458 : ℚ)) + ((324335898383282224 : ℚ) * (x 2)) + ((881964979558098078 : ℚ) * (x 4)) + ((440966948255131288 : ℚ) * (x 5)) + ((-(333943637835033766 : ℚ)) * (x 6)) + ((846058820300 : ℚ) * (x 7))) ≤ (0 : ℚ))
def Predicate22 (x : ℕ → ℚ) : Prop := (((-(1789324278194824283647858 : ℚ)) + ((324335870399423920 : ℚ) * (x 2)) + ((881966102221797046 : ℚ) * (x 4)) + ((440968108968144540 : ℚ) * (x 5)) + ((-(333886245069860026 : ℚ)) * (x 6)) + ((2044818392960 : ℚ) * (x 7))) ≤ (0 : ℚ))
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
def P200 (x : ℕ→ℚ) : Prop := 105120636 + (-408)*x 4 + (-408)*x 5 + (16480)*x 6 + (-408)*x 7<0
def P201 (x : ℕ→ℚ) : Prop := 110363511 + (-1)*x 2 + (-408)*x 4 + (-408)*x 5 + (16480)*x 6 + (-408)*x 7<0
def P202 (x : ℕ→ℚ) : Prop := -1343268853917395750309502 + (243040972187908877)*x 2 + (675688060815631038)*x 4 + (337836352765126964)*x 5 + (-23511719781025218)*x 6 + (505492237364)*x 7≤0
def P203 (x : ℕ→ℚ) : Prop := -1343265518674370414854837 + (243040961041700680)*x 2 + (675688163908146008)*x 4 + (337836471351941036)*x 5 + (-23480083844389616)*x 6 + (639572623136)*x 7≤0
def P204 (x : ℕ→ℚ) : Prop := -2686537707224856311921998 + (486081944265459257)*x 2 + (1351376121324451474)*x 4 + (675672705376852228)*x 5 + (-47023439551376426)*x 6 + (1010984474728)*x 7≤0
def P205 (x : ℕ→ℚ) : Prop := -2686531036738805641012668 + (486081921973042863)*x 2 + (1351376327509481414)*x 4 + (675672942550480372)*x 5 + (-46960167678105222)*x 6 + (1279145246272)*x 7≤0
def FlatPriceFailure (x : ℕ→ℚ) : Prop := P200 x ∨ P201 x ∨ P202 x ∨ P203 x ∨ P204 x ∨ P205 x
theorem flat_price_failure {x : ℕ → ℚ} {wf n₀ n₁ n₃ e : ℤ}
    (hw : x 2=wf) (ha : x 4=n₀) (hb : x 5=n₁) (hc : x 6=n₃) (he : x 7=e)
    (unpaid : ¬B6412FlatH16Total.EncodedPass wf n₀ n₁ n₃ e) : FlatPriceFailure x := by
  classical
  by_contra no
  simp only [FlatPriceFailure,not_or] at no
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := no
  unfold P200 at h₁
  unfold P201 at h₂
  unfold P202 at h₃
  unfold P203 at h₄
  unfold P204 at h₅
  unfold P205 at h₆
  rw [ha,hb,hc,he] at h₁
  rw [hw,ha,hb,hc,he] at h₂ h₃ h₄ h₅ h₆
  have lift_nonneg (z : ℤ) (h : (0:ℚ) ≤ z) : 0 ≤ z := by exact_mod_cast h
  apply unpaid
  refine ⟨?_,?_,?_⟩
  · apply lift_nonneg <;> push_cast <;> linarith only [le_of_not_gt h₁]
  · apply lift_nonneg <;> push_cast <;> linarith only [le_of_not_gt h₂]
  · intro q hq upper
    apply (Int.cast_pos (R := ℚ)).mp
    rcases hq with rfl|rfl <;> cases upper <;> norm_num [B6412FlatH16Total.encodedMargin] <;> push_cast <;>
      linarith only [lt_of_not_ge h₃,lt_of_not_ge h₄,lt_of_not_ge h₅,lt_of_not_ge h₆]
def P101 (x : ℕ→ℚ) : Prop := -5540540 + (1)*x 2≤0
def P106 (x : ℕ→ℚ) : Prop := -5518542 + (1)*x 2 + (-2)*x 6≤0
private theorem cut0 (x : ℕ→ℚ) (r1 : Predicate1 x) (r3 : Predicate3 x) (r5 : Predicate5 x) (r6 : Predicate6 x) (r7 : Predicate7 x) (r9 : Predicate9 x) (r10 : Predicate10 x) (r12 : Predicate12 x) (r13 : Predicate13 x) (r14 : Predicate14 x) : False := by
  simp only [Predicate1, Predicate3, Predicate5, Predicate6, Predicate7, Predicate9, Predicate10, Predicate12, Predicate13, Predicate14] at *
  linarith only [r1, r3, r5, r6, r7, r9, r10, r12, r13, r14]
private theorem cut1 (x : ℕ→ℚ) (r1 : Predicate1 x) (r3 : Predicate3 x) (r5 : Predicate5 x) (r6 : Predicate6 x) (r8 : Predicate8 x) (r9 : Predicate9 x) (r10 : Predicate10 x) (r12 : Predicate12 x) (r13 : Predicate13 x) (r17 : Predicate17 x) : False := by
  simp only [Predicate1, Predicate3, Predicate5, Predicate6, Predicate8, Predicate9, Predicate10, Predicate12, Predicate13, Predicate17] at *
  linarith only [r1, r3, r5, r6, r8, r9, r10, r12, r13, r17]
private theorem cut2 (x : ℕ→ℚ) (r1 : Predicate1 x) (r3 : Predicate3 x) (r4 : Predicate4 x) (r5 : Predicate5 x) (r6 : Predicate6 x) (r7 : Predicate7 x) (r9 : Predicate9 x) (r10 : Predicate10 x) (r12 : Predicate12 x) (r14 : Predicate14 x) (r18 : Predicate18 x) : False := by
  simp only [Predicate1, Predicate3, Predicate4, Predicate5, Predicate6, Predicate7, Predicate9, Predicate10, Predicate12, Predicate14, Predicate18] at *
  linarith only [r1, r3, r4, r5, r6, r7, r9, r10, r12, r14, r18]
private theorem cut3 (x : ℕ→ℚ) (r1 : Predicate1 x) (r3 : Predicate3 x) (r4 : Predicate4 x) (r5 : Predicate5 x) (r6 : Predicate6 x) (r8 : Predicate8 x) (r9 : Predicate9 x) (r10 : Predicate10 x) (r12 : Predicate12 x) (r17 : Predicate17 x) (r18 : Predicate18 x) : False := by
  simp only [Predicate1, Predicate3, Predicate4, Predicate5, Predicate6, Predicate8, Predicate9, Predicate10, Predicate12, Predicate17, Predicate18] at *
  linarith only [r1, r3, r4, r5, r6, r8, r9, r10, r12, r17, r18]
private theorem cut4 (x : ℕ→ℚ) (r0 : Predicate0 x) (r2 : Predicate2 x) (r3 : Predicate3 x) (r4 : Predicate4 x) (r5 : Predicate5 x) (r7 : Predicate7 x) (r9 : Predicate9 x) (r10 : Predicate10 x) (r12 : Predicate12 x) (r14 : Predicate14 x) (r19 : Predicate19 x) (r101 : P101 x) : False := by
  simp only [Predicate0, Predicate2, Predicate3, Predicate4, Predicate5, Predicate7, Predicate9, Predicate10, Predicate12, Predicate14, Predicate19, P101] at *
  linarith only [r0, r2, r3, r4, r5, r7, r9, r10, r12, r14, r19, r101]
private theorem cut5 (x : ℕ→ℚ) (r0 : Predicate0 x) (r2 : Predicate2 x) (r3 : Predicate3 x) (r4 : Predicate4 x) (r5 : Predicate5 x) (r9 : Predicate9 x) (r10 : Predicate10 x) (r12 : Predicate12 x) (r15 : Predicate15 x) (r17 : Predicate17 x) (r19 : Predicate19 x) (r101 : P101 x) : False := by
  simp only [Predicate0, Predicate2, Predicate3, Predicate4, Predicate5, Predicate9, Predicate10, Predicate12, Predicate15, Predicate17, Predicate19, P101] at *
  linarith only [r0, r2, r3, r4, r5, r9, r10, r12, r15, r17, r19, r101]
private theorem cut6 (x : ℕ→ℚ) (r0 : Predicate0 x) (r3 : Predicate3 x) (r4 : Predicate4 x) (r5 : Predicate5 x) (r9 : Predicate9 x) (r10 : Predicate10 x) (r12 : Predicate12 x) (r16 : Predicate16 x) (r17 : Predicate17 x) (r19 : Predicate19 x) (r106 : P106 x) (r200 : P200 x) : False := by
  simp only [Predicate0, Predicate3, Predicate4, Predicate5, Predicate9, Predicate10, Predicate12, Predicate16, Predicate17, Predicate19, P106, P200] at *
  linarith only [r0, r3, r4, r5, r9, r10, r12, r16, r17, r19, r106, r200]
private theorem cut7 (x : ℕ→ℚ) (r0 : Predicate0 x) (r3 : Predicate3 x) (r4 : Predicate4 x) (r5 : Predicate5 x) (r9 : Predicate9 x) (r10 : Predicate10 x) (r12 : Predicate12 x) (r16 : Predicate16 x) (r17 : Predicate17 x) (r19 : Predicate19 x) (r106 : P106 x) (r201 : P201 x) : False := by
  simp only [Predicate0, Predicate3, Predicate4, Predicate5, Predicate9, Predicate10, Predicate12, Predicate16, Predicate17, Predicate19, P106, P201] at *
  linarith only [r0, r3, r4, r5, r9, r10, r12, r16, r17, r19, r106, r201]
private theorem cut8 (x : ℕ→ℚ) (r0 : Predicate0 x) (r2 : Predicate2 x) (r4 : Predicate4 x) (r5 : Predicate5 x) (r9 : Predicate9 x) (r10 : Predicate10 x) (r11 : Predicate11 x) (r12 : Predicate12 x) (r16 : Predicate16 x) (r17 : Predicate17 x) (r19 : Predicate19 x) (r202 : P202 x) : False := by
  simp only [Predicate0, Predicate2, Predicate4, Predicate5, Predicate9, Predicate10, Predicate11, Predicate12, Predicate16, Predicate17, Predicate19, P202] at *
  linarith only [r0, r2, r4, r5, r9, r10, r11, r12, r16, r17, r19, r202]
private theorem cut9 (x : ℕ→ℚ) (r0 : Predicate0 x) (r2 : Predicate2 x) (r4 : Predicate4 x) (r5 : Predicate5 x) (r9 : Predicate9 x) (r10 : Predicate10 x) (r11 : Predicate11 x) (r12 : Predicate12 x) (r16 : Predicate16 x) (r17 : Predicate17 x) (r19 : Predicate19 x) (r203 : P203 x) : False := by
  simp only [Predicate0, Predicate2, Predicate4, Predicate5, Predicate9, Predicate10, Predicate11, Predicate12, Predicate16, Predicate17, Predicate19, P203] at *
  linarith only [r0, r2, r4, r5, r9, r10, r11, r12, r16, r17, r19, r203]
private theorem cut10 (x : ℕ→ℚ) (r0 : Predicate0 x) (r2 : Predicate2 x) (r4 : Predicate4 x) (r5 : Predicate5 x) (r9 : Predicate9 x) (r10 : Predicate10 x) (r11 : Predicate11 x) (r12 : Predicate12 x) (r16 : Predicate16 x) (r17 : Predicate17 x) (r19 : Predicate19 x) (r204 : P204 x) : False := by
  simp only [Predicate0, Predicate2, Predicate4, Predicate5, Predicate9, Predicate10, Predicate11, Predicate12, Predicate16, Predicate17, Predicate19, P204] at *
  linarith only [r0, r2, r4, r5, r9, r10, r11, r12, r16, r17, r19, r204]
private theorem cut11 (x : ℕ→ℚ) (r0 : Predicate0 x) (r2 : Predicate2 x) (r4 : Predicate4 x) (r5 : Predicate5 x) (r9 : Predicate9 x) (r10 : Predicate10 x) (r11 : Predicate11 x) (r12 : Predicate12 x) (r16 : Predicate16 x) (r17 : Predicate17 x) (r19 : Predicate19 x) (r205 : P205 x) : False := by
  simp only [Predicate0, Predicate2, Predicate4, Predicate5, Predicate9, Predicate10, Predicate11, Predicate12, Predicate16, Predicate17, Predicate19, P205] at *
  linarith only [r0, r2, r4, r5, r9, r10, r11, r12, r16, r17, r19, r205]
private theorem cut12 (x : ℕ→ℚ) (r0 : Predicate0 x) (r2 : Predicate2 x) (r3 : Predicate3 x) (r4 : Predicate4 x) (r5 : Predicate5 x) (r7 : Predicate7 x) (r9 : Predicate9 x) (r10 : Predicate10 x) (r12 : Predicate12 x) (r14 : Predicate14 x) (r20 : Predicate20 x) (r101 : P101 x) : False := by
  simp only [Predicate0, Predicate2, Predicate3, Predicate4, Predicate5, Predicate7, Predicate9, Predicate10, Predicate12, Predicate14, Predicate20, P101] at *
  linarith only [r0, r2, r3, r4, r5, r7, r9, r10, r12, r14, r20, r101]
private theorem cut13 (x : ℕ→ℚ) (r0 : Predicate0 x) (r2 : Predicate2 x) (r3 : Predicate3 x) (r4 : Predicate4 x) (r5 : Predicate5 x) (r9 : Predicate9 x) (r10 : Predicate10 x) (r12 : Predicate12 x) (r15 : Predicate15 x) (r17 : Predicate17 x) (r20 : Predicate20 x) (r101 : P101 x) : False := by
  simp only [Predicate0, Predicate2, Predicate3, Predicate4, Predicate5, Predicate9, Predicate10, Predicate12, Predicate15, Predicate17, Predicate20, P101] at *
  linarith only [r0, r2, r3, r4, r5, r9, r10, r12, r15, r17, r20, r101]
private theorem cut14 (x : ℕ→ℚ) (r0 : Predicate0 x) (r3 : Predicate3 x) (r4 : Predicate4 x) (r5 : Predicate5 x) (r9 : Predicate9 x) (r10 : Predicate10 x) (r12 : Predicate12 x) (r16 : Predicate16 x) (r17 : Predicate17 x) (r20 : Predicate20 x) (r106 : P106 x) (r200 : P200 x) : False := by
  simp only [Predicate0, Predicate3, Predicate4, Predicate5, Predicate9, Predicate10, Predicate12, Predicate16, Predicate17, Predicate20, P106, P200] at *
  linarith only [r0, r3, r4, r5, r9, r10, r12, r16, r17, r20, r106, r200]
private theorem cut15 (x : ℕ→ℚ) (r0 : Predicate0 x) (r3 : Predicate3 x) (r4 : Predicate4 x) (r5 : Predicate5 x) (r9 : Predicate9 x) (r10 : Predicate10 x) (r12 : Predicate12 x) (r16 : Predicate16 x) (r17 : Predicate17 x) (r20 : Predicate20 x) (r106 : P106 x) (r201 : P201 x) : False := by
  simp only [Predicate0, Predicate3, Predicate4, Predicate5, Predicate9, Predicate10, Predicate12, Predicate16, Predicate17, Predicate20, P106, P201] at *
  linarith only [r0, r3, r4, r5, r9, r10, r12, r16, r17, r20, r106, r201]
private theorem cut16 (x : ℕ→ℚ) (r0 : Predicate0 x) (r2 : Predicate2 x) (r4 : Predicate4 x) (r5 : Predicate5 x) (r9 : Predicate9 x) (r10 : Predicate10 x) (r11 : Predicate11 x) (r12 : Predicate12 x) (r16 : Predicate16 x) (r17 : Predicate17 x) (r20 : Predicate20 x) (r202 : P202 x) : False := by
  simp only [Predicate0, Predicate2, Predicate4, Predicate5, Predicate9, Predicate10, Predicate11, Predicate12, Predicate16, Predicate17, Predicate20, P202] at *
  linarith only [r0, r2, r4, r5, r9, r10, r11, r12, r16, r17, r20, r202]
private theorem cut17 (x : ℕ→ℚ) (r0 : Predicate0 x) (r2 : Predicate2 x) (r4 : Predicate4 x) (r5 : Predicate5 x) (r9 : Predicate9 x) (r10 : Predicate10 x) (r11 : Predicate11 x) (r12 : Predicate12 x) (r16 : Predicate16 x) (r17 : Predicate17 x) (r20 : Predicate20 x) (r203 : P203 x) : False := by
  simp only [Predicate0, Predicate2, Predicate4, Predicate5, Predicate9, Predicate10, Predicate11, Predicate12, Predicate16, Predicate17, Predicate20, P203] at *
  linarith only [r0, r2, r4, r5, r9, r10, r11, r12, r16, r17, r20, r203]
private theorem cut18 (x : ℕ→ℚ) (r0 : Predicate0 x) (r2 : Predicate2 x) (r4 : Predicate4 x) (r5 : Predicate5 x) (r9 : Predicate9 x) (r10 : Predicate10 x) (r11 : Predicate11 x) (r12 : Predicate12 x) (r16 : Predicate16 x) (r17 : Predicate17 x) (r20 : Predicate20 x) (r204 : P204 x) : False := by
  simp only [Predicate0, Predicate2, Predicate4, Predicate5, Predicate9, Predicate10, Predicate11, Predicate12, Predicate16, Predicate17, Predicate20, P204] at *
  linarith only [r0, r2, r4, r5, r9, r10, r11, r12, r16, r17, r20, r204]
private theorem cut19 (x : ℕ→ℚ) (r0 : Predicate0 x) (r2 : Predicate2 x) (r4 : Predicate4 x) (r5 : Predicate5 x) (r9 : Predicate9 x) (r10 : Predicate10 x) (r11 : Predicate11 x) (r12 : Predicate12 x) (r16 : Predicate16 x) (r17 : Predicate17 x) (r20 : Predicate20 x) (r205 : P205 x) : False := by
  simp only [Predicate0, Predicate2, Predicate4, Predicate5, Predicate9, Predicate10, Predicate11, Predicate12, Predicate16, Predicate17, Predicate20, P205] at *
  linarith only [r0, r2, r4, r5, r9, r10, r11, r12, r16, r17, r20, r205]
private theorem cut20 (x : ℕ→ℚ) (r0 : Predicate0 x) (r2 : Predicate2 x) (r3 : Predicate3 x) (r4 : Predicate4 x) (r5 : Predicate5 x) (r7 : Predicate7 x) (r9 : Predicate9 x) (r10 : Predicate10 x) (r12 : Predicate12 x) (r14 : Predicate14 x) (r21 : Predicate21 x) (r101 : P101 x) : False := by
  simp only [Predicate0, Predicate2, Predicate3, Predicate4, Predicate5, Predicate7, Predicate9, Predicate10, Predicate12, Predicate14, Predicate21, P101] at *
  linarith only [r0, r2, r3, r4, r5, r7, r9, r10, r12, r14, r21, r101]
private theorem cut21 (x : ℕ→ℚ) (r0 : Predicate0 x) (r2 : Predicate2 x) (r3 : Predicate3 x) (r4 : Predicate4 x) (r5 : Predicate5 x) (r9 : Predicate9 x) (r10 : Predicate10 x) (r12 : Predicate12 x) (r15 : Predicate15 x) (r17 : Predicate17 x) (r21 : Predicate21 x) (r101 : P101 x) : False := by
  simp only [Predicate0, Predicate2, Predicate3, Predicate4, Predicate5, Predicate9, Predicate10, Predicate12, Predicate15, Predicate17, Predicate21, P101] at *
  linarith only [r0, r2, r3, r4, r5, r9, r10, r12, r15, r17, r21, r101]
private theorem cut22 (x : ℕ→ℚ) (r0 : Predicate0 x) (r3 : Predicate3 x) (r4 : Predicate4 x) (r5 : Predicate5 x) (r9 : Predicate9 x) (r10 : Predicate10 x) (r12 : Predicate12 x) (r16 : Predicate16 x) (r17 : Predicate17 x) (r21 : Predicate21 x) (r106 : P106 x) (r200 : P200 x) : False := by
  simp only [Predicate0, Predicate3, Predicate4, Predicate5, Predicate9, Predicate10, Predicate12, Predicate16, Predicate17, Predicate21, P106, P200] at *
  linarith only [r0, r3, r4, r5, r9, r10, r12, r16, r17, r21, r106, r200]
private theorem cut23 (x : ℕ→ℚ) (r0 : Predicate0 x) (r3 : Predicate3 x) (r4 : Predicate4 x) (r5 : Predicate5 x) (r9 : Predicate9 x) (r10 : Predicate10 x) (r12 : Predicate12 x) (r16 : Predicate16 x) (r17 : Predicate17 x) (r21 : Predicate21 x) (r106 : P106 x) (r201 : P201 x) : False := by
  simp only [Predicate0, Predicate3, Predicate4, Predicate5, Predicate9, Predicate10, Predicate12, Predicate16, Predicate17, Predicate21, P106, P201] at *
  linarith only [r0, r3, r4, r5, r9, r10, r12, r16, r17, r21, r106, r201]
private theorem cut24 (x : ℕ→ℚ) (r0 : Predicate0 x) (r2 : Predicate2 x) (r4 : Predicate4 x) (r5 : Predicate5 x) (r9 : Predicate9 x) (r10 : Predicate10 x) (r11 : Predicate11 x) (r12 : Predicate12 x) (r16 : Predicate16 x) (r17 : Predicate17 x) (r21 : Predicate21 x) (r202 : P202 x) : False := by
  simp only [Predicate0, Predicate2, Predicate4, Predicate5, Predicate9, Predicate10, Predicate11, Predicate12, Predicate16, Predicate17, Predicate21, P202] at *
  linarith only [r0, r2, r4, r5, r9, r10, r11, r12, r16, r17, r21, r202]
private theorem cut25 (x : ℕ→ℚ) (r0 : Predicate0 x) (r2 : Predicate2 x) (r4 : Predicate4 x) (r5 : Predicate5 x) (r9 : Predicate9 x) (r10 : Predicate10 x) (r11 : Predicate11 x) (r12 : Predicate12 x) (r16 : Predicate16 x) (r17 : Predicate17 x) (r21 : Predicate21 x) (r203 : P203 x) : False := by
  simp only [Predicate0, Predicate2, Predicate4, Predicate5, Predicate9, Predicate10, Predicate11, Predicate12, Predicate16, Predicate17, Predicate21, P203] at *
  linarith only [r0, r2, r4, r5, r9, r10, r11, r12, r16, r17, r21, r203]
private theorem cut26 (x : ℕ→ℚ) (r0 : Predicate0 x) (r2 : Predicate2 x) (r4 : Predicate4 x) (r5 : Predicate5 x) (r9 : Predicate9 x) (r10 : Predicate10 x) (r11 : Predicate11 x) (r12 : Predicate12 x) (r16 : Predicate16 x) (r17 : Predicate17 x) (r21 : Predicate21 x) (r204 : P204 x) : False := by
  simp only [Predicate0, Predicate2, Predicate4, Predicate5, Predicate9, Predicate10, Predicate11, Predicate12, Predicate16, Predicate17, Predicate21, P204] at *
  linarith only [r0, r2, r4, r5, r9, r10, r11, r12, r16, r17, r21, r204]
private theorem cut27 (x : ℕ→ℚ) (r0 : Predicate0 x) (r2 : Predicate2 x) (r4 : Predicate4 x) (r5 : Predicate5 x) (r9 : Predicate9 x) (r10 : Predicate10 x) (r11 : Predicate11 x) (r12 : Predicate12 x) (r16 : Predicate16 x) (r17 : Predicate17 x) (r21 : Predicate21 x) (r205 : P205 x) : False := by
  simp only [Predicate0, Predicate2, Predicate4, Predicate5, Predicate9, Predicate10, Predicate11, Predicate12, Predicate16, Predicate17, Predicate21, P205] at *
  linarith only [r0, r2, r4, r5, r9, r10, r11, r12, r16, r17, r21, r205]
private theorem cut28 (x : ℕ→ℚ) (r0 : Predicate0 x) (r2 : Predicate2 x) (r3 : Predicate3 x) (r4 : Predicate4 x) (r5 : Predicate5 x) (r7 : Predicate7 x) (r9 : Predicate9 x) (r10 : Predicate10 x) (r12 : Predicate12 x) (r14 : Predicate14 x) (r22 : Predicate22 x) (r101 : P101 x) : False := by
  simp only [Predicate0, Predicate2, Predicate3, Predicate4, Predicate5, Predicate7, Predicate9, Predicate10, Predicate12, Predicate14, Predicate22, P101] at *
  linarith only [r0, r2, r3, r4, r5, r7, r9, r10, r12, r14, r22, r101]
private theorem cut29 (x : ℕ→ℚ) (r0 : Predicate0 x) (r2 : Predicate2 x) (r3 : Predicate3 x) (r4 : Predicate4 x) (r5 : Predicate5 x) (r9 : Predicate9 x) (r10 : Predicate10 x) (r12 : Predicate12 x) (r15 : Predicate15 x) (r17 : Predicate17 x) (r22 : Predicate22 x) (r101 : P101 x) : False := by
  simp only [Predicate0, Predicate2, Predicate3, Predicate4, Predicate5, Predicate9, Predicate10, Predicate12, Predicate15, Predicate17, Predicate22, P101] at *
  linarith only [r0, r2, r3, r4, r5, r9, r10, r12, r15, r17, r22, r101]
private theorem cut30 (x : ℕ→ℚ) (r0 : Predicate0 x) (r3 : Predicate3 x) (r4 : Predicate4 x) (r5 : Predicate5 x) (r9 : Predicate9 x) (r10 : Predicate10 x) (r12 : Predicate12 x) (r16 : Predicate16 x) (r17 : Predicate17 x) (r22 : Predicate22 x) (r106 : P106 x) (r200 : P200 x) : False := by
  simp only [Predicate0, Predicate3, Predicate4, Predicate5, Predicate9, Predicate10, Predicate12, Predicate16, Predicate17, Predicate22, P106, P200] at *
  linarith only [r0, r3, r4, r5, r9, r10, r12, r16, r17, r22, r106, r200]
private theorem cut31 (x : ℕ→ℚ) (r0 : Predicate0 x) (r3 : Predicate3 x) (r4 : Predicate4 x) (r5 : Predicate5 x) (r9 : Predicate9 x) (r10 : Predicate10 x) (r12 : Predicate12 x) (r16 : Predicate16 x) (r17 : Predicate17 x) (r22 : Predicate22 x) (r106 : P106 x) (r201 : P201 x) : False := by
  simp only [Predicate0, Predicate3, Predicate4, Predicate5, Predicate9, Predicate10, Predicate12, Predicate16, Predicate17, Predicate22, P106, P201] at *
  linarith only [r0, r3, r4, r5, r9, r10, r12, r16, r17, r22, r106, r201]
private theorem cut32 (x : ℕ→ℚ) (r0 : Predicate0 x) (r2 : Predicate2 x) (r4 : Predicate4 x) (r5 : Predicate5 x) (r9 : Predicate9 x) (r10 : Predicate10 x) (r11 : Predicate11 x) (r12 : Predicate12 x) (r16 : Predicate16 x) (r17 : Predicate17 x) (r22 : Predicate22 x) (r202 : P202 x) : False := by
  simp only [Predicate0, Predicate2, Predicate4, Predicate5, Predicate9, Predicate10, Predicate11, Predicate12, Predicate16, Predicate17, Predicate22, P202] at *
  linarith only [r0, r2, r4, r5, r9, r10, r11, r12, r16, r17, r22, r202]
private theorem cut33 (x : ℕ→ℚ) (r0 : Predicate0 x) (r2 : Predicate2 x) (r4 : Predicate4 x) (r5 : Predicate5 x) (r9 : Predicate9 x) (r10 : Predicate10 x) (r11 : Predicate11 x) (r12 : Predicate12 x) (r16 : Predicate16 x) (r17 : Predicate17 x) (r22 : Predicate22 x) (r203 : P203 x) : False := by
  simp only [Predicate0, Predicate2, Predicate4, Predicate5, Predicate9, Predicate10, Predicate11, Predicate12, Predicate16, Predicate17, Predicate22, P203] at *
  linarith only [r0, r2, r4, r5, r9, r10, r11, r12, r16, r17, r22, r203]
private theorem cut34 (x : ℕ→ℚ) (r0 : Predicate0 x) (r2 : Predicate2 x) (r4 : Predicate4 x) (r5 : Predicate5 x) (r9 : Predicate9 x) (r10 : Predicate10 x) (r11 : Predicate11 x) (r12 : Predicate12 x) (r16 : Predicate16 x) (r17 : Predicate17 x) (r22 : Predicate22 x) (r204 : P204 x) : False := by
  simp only [Predicate0, Predicate2, Predicate4, Predicate5, Predicate9, Predicate10, Predicate11, Predicate12, Predicate16, Predicate17, Predicate22, P204] at *
  linarith only [r0, r2, r4, r5, r9, r10, r11, r12, r16, r17, r22, r204]
private theorem cut35 (x : ℕ→ℚ) (r0 : Predicate0 x) (r2 : Predicate2 x) (r4 : Predicate4 x) (r5 : Predicate5 x) (r9 : Predicate9 x) (r10 : Predicate10 x) (r11 : Predicate11 x) (r12 : Predicate12 x) (r16 : Predicate16 x) (r17 : Predicate17 x) (r22 : Predicate22 x) (r205 : P205 x) : False := by
  simp only [Predicate0, Predicate2, Predicate4, Predicate5, Predicate9, Predicate10, Predicate11, Predicate12, Predicate16, Predicate17, Predicate22, P205] at *
  linarith only [r0, r2, r4, r5, r9, r10, r11, r12, r16, r17, r22, r205]
theorem exclude_rows (x : ℕ→ℚ) (source : NativeRows x) (r101 : P101 x) (r106 : P106 x) (f0 : PriceFailure x) (f1 : CompanionUpper x) (f2 : PolarLower x) (f3 : FlatPriceFailure x) : False := by
  rcases f0 with r13|r18|r19|r20|r21|r22 <;> rcases f1 with r14|r17 <;> rcases f2 with r15|r16
  · exact cut0 x source.row1 source.row3 source.row5 source.row6 source.row7 source.row9 source.row10 source.row12 r13 r14
  · exact cut0 x source.row1 source.row3 source.row5 source.row6 source.row7 source.row9 source.row10 source.row12 r13 r14
  · exact cut1 x source.row1 source.row3 source.row5 source.row6 source.row8 source.row9 source.row10 source.row12 r13 r17
  · exact cut1 x source.row1 source.row3 source.row5 source.row6 source.row8 source.row9 source.row10 source.row12 r13 r17
  · exact cut2 x source.row1 source.row3 source.row4 source.row5 source.row6 source.row7 source.row9 source.row10 source.row12 r14 r18
  · exact cut2 x source.row1 source.row3 source.row4 source.row5 source.row6 source.row7 source.row9 source.row10 source.row12 r14 r18
  · exact cut3 x source.row1 source.row3 source.row4 source.row5 source.row6 source.row8 source.row9 source.row10 source.row12 r17 r18
  · exact cut3 x source.row1 source.row3 source.row4 source.row5 source.row6 source.row8 source.row9 source.row10 source.row12 r17 r18
  · exact cut4 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row7 source.row9 source.row10 source.row12 r14 r19 r101
  · exact cut4 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row7 source.row9 source.row10 source.row12 r14 r19 r101
  · exact cut5 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row9 source.row10 source.row12 r15 r17 r19 r101
  · rcases f3 with r200|r201|r202|r203|r204|r205
    · exact cut6 x source.row0 source.row3 source.row4 source.row5 source.row9 source.row10 source.row12 r16 r17 r19 r106 r200
    · exact cut7 x source.row0 source.row3 source.row4 source.row5 source.row9 source.row10 source.row12 r16 r17 r19 r106 r201
    · exact cut8 x source.row0 source.row2 source.row4 source.row5 source.row9 source.row10 source.row11 source.row12 r16 r17 r19 r202
    · exact cut9 x source.row0 source.row2 source.row4 source.row5 source.row9 source.row10 source.row11 source.row12 r16 r17 r19 r203
    · exact cut10 x source.row0 source.row2 source.row4 source.row5 source.row9 source.row10 source.row11 source.row12 r16 r17 r19 r204
    · exact cut11 x source.row0 source.row2 source.row4 source.row5 source.row9 source.row10 source.row11 source.row12 r16 r17 r19 r205
  · exact cut12 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row7 source.row9 source.row10 source.row12 r14 r20 r101
  · exact cut12 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row7 source.row9 source.row10 source.row12 r14 r20 r101
  · exact cut13 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row9 source.row10 source.row12 r15 r17 r20 r101
  · rcases f3 with r200|r201|r202|r203|r204|r205
    · exact cut14 x source.row0 source.row3 source.row4 source.row5 source.row9 source.row10 source.row12 r16 r17 r20 r106 r200
    · exact cut15 x source.row0 source.row3 source.row4 source.row5 source.row9 source.row10 source.row12 r16 r17 r20 r106 r201
    · exact cut16 x source.row0 source.row2 source.row4 source.row5 source.row9 source.row10 source.row11 source.row12 r16 r17 r20 r202
    · exact cut17 x source.row0 source.row2 source.row4 source.row5 source.row9 source.row10 source.row11 source.row12 r16 r17 r20 r203
    · exact cut18 x source.row0 source.row2 source.row4 source.row5 source.row9 source.row10 source.row11 source.row12 r16 r17 r20 r204
    · exact cut19 x source.row0 source.row2 source.row4 source.row5 source.row9 source.row10 source.row11 source.row12 r16 r17 r20 r205
  · exact cut20 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row7 source.row9 source.row10 source.row12 r14 r21 r101
  · exact cut20 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row7 source.row9 source.row10 source.row12 r14 r21 r101
  · exact cut21 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row9 source.row10 source.row12 r15 r17 r21 r101
  · rcases f3 with r200|r201|r202|r203|r204|r205
    · exact cut22 x source.row0 source.row3 source.row4 source.row5 source.row9 source.row10 source.row12 r16 r17 r21 r106 r200
    · exact cut23 x source.row0 source.row3 source.row4 source.row5 source.row9 source.row10 source.row12 r16 r17 r21 r106 r201
    · exact cut24 x source.row0 source.row2 source.row4 source.row5 source.row9 source.row10 source.row11 source.row12 r16 r17 r21 r202
    · exact cut25 x source.row0 source.row2 source.row4 source.row5 source.row9 source.row10 source.row11 source.row12 r16 r17 r21 r203
    · exact cut26 x source.row0 source.row2 source.row4 source.row5 source.row9 source.row10 source.row11 source.row12 r16 r17 r21 r204
    · exact cut27 x source.row0 source.row2 source.row4 source.row5 source.row9 source.row10 source.row11 source.row12 r16 r17 r21 r205
  · exact cut28 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row7 source.row9 source.row10 source.row12 r14 r22 r101
  · exact cut28 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row7 source.row9 source.row10 source.row12 r14 r22 r101
  · exact cut29 x source.row0 source.row2 source.row3 source.row4 source.row5 source.row9 source.row10 source.row12 r15 r17 r22 r101
  · rcases f3 with r200|r201|r202|r203|r204|r205
    · exact cut30 x source.row0 source.row3 source.row4 source.row5 source.row9 source.row10 source.row12 r16 r17 r22 r106 r200
    · exact cut31 x source.row0 source.row3 source.row4 source.row5 source.row9 source.row10 source.row12 r16 r17 r22 r106 r201
    · exact cut32 x source.row0 source.row2 source.row4 source.row5 source.row9 source.row10 source.row11 source.row12 r16 r17 r22 r202
    · exact cut33 x source.row0 source.row2 source.row4 source.row5 source.row9 source.row10 source.row11 source.row12 r16 r17 r22 r203
    · exact cut34 x source.row0 source.row2 source.row4 source.row5 source.row9 source.row10 source.row11 source.row12 r16 r17 r22 r204
    · exact cut35 x source.row0 source.row2 source.row4 source.row5 source.row9 source.row10 source.row11 source.row12 r16 r17 r22 r205
#print axioms exclude_rows
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.flatWronskianNative6412
