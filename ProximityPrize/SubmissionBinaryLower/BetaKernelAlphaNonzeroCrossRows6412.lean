import ProximityPrize.SubmissionBinaryLower.H16ExtendedFailure6412
import ProximityPrize.SubmissionBinaryLower.BetaKernelFlatWronskianRows
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 2800000
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.alphaNonzeroCross6412
def Predicate0 (x : ℕ → ℚ) : Prop := ((x 4) ≥ (0 : ℚ))
def Predicate1 (x : ℕ → ℚ) : Prop := ((x 5) ≥ (0 : ℚ))
def Predicate2 (x : ℕ → ℚ) : Prop := ((x 6) ≥ (0 : ℚ))
def Predicate3 (x : ℕ → ℚ) : Prop := ((x 7) ≥ (0 : ℚ))
def Predicate4 (x : ℕ → ℚ) : Prop := (((x 7) + ((3 : ℚ) * (x 6))) ≤ (75002 : ℚ))
def Predicate5 (x : ℕ → ℚ) : Prop := ((x 2) = ((x 1) + (5242874 : ℚ)))
def Predicate6 (x : ℕ → ℚ) : Prop := ((x 3) = ((x 4) + (x 5)))
def Predicate7 (x : ℕ → ℚ) : Prop := (((x 1) + ((2 : ℚ) * (x 3))) < (421270 : ℚ))
def Predicate8 (x : ℕ → ℚ) : Prop := ((x 8) ≤ (x 1))
def Predicate9 (x : ℕ → ℚ) : Prop := (((x 9) + (2 : ℚ)) ≤ (x 1))
def Predicate10 (x : ℕ → ℚ) : Prop := ((x 12) ≥ (0 : ℚ))
def Predicate11 (x : ℕ → ℚ) : Prop := (((x 10) + (x 12) + (5 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
def Predicate12 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 13)) + (x 12) + (3 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
def Predicate13 (x : ℕ → ℚ) : Prop := ((x 13) = ((x 15) + ((2 : ℚ) * (x 16))))
def Predicate14 (x : ℕ → ℚ) : Prop := (((524288 : ℚ) - (x 21) - (x 17)) ≤ (x 22))
def Predicate15 (x : ℕ → ℚ) : Prop := ((((4 : ℚ) * (x 17)) + ((2 : ℚ) * (x 18))) ≤ (x 15))
def Predicate16 (x : ℕ → ℚ) : Prop := (((524288 : ℚ) + ((4 : ℚ) * (x 6))) ≤ ((x 14) + (x 10) + ((3 : ℚ) * (x 3))))
def Predicate17 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (((1048576 : ℚ) + (x 13)) - (x 11))) + ((2 : ℚ) * (x 22))) ≤ (((4 : ℚ) * (x 10)) + (x 19) + (x 18) + ((14 : ℚ) * (x 3)) + ((-16 : ℚ) * (x 6))))
def Predicate18 (x : ℕ → ℚ) : Prop := (((((((134592119 : ℚ) + ((-(560 : ℚ)) * (x 4))) + ((-(560 : ℚ)) * (x 5))) + ((11040 : ℚ) * (x 6))) + ((-(560 : ℚ)) * (x 7))) < (0 : ℚ)))
def Predicate19 (x : ℕ → ℚ) : Prop := ((x 11) ≤ ((x 13) + (x 1) + (-4 : ℚ)))
def Predicate20 (x : ℕ → ℚ) : Prop := (((4 : ℚ) * (x 21)) ≤ ((x 1) - (x 8) - (4 : ℚ)))
def Predicate21 (x : ℕ → ℚ) : Prop := (((x 19) + (x 14)) ≤ ((x 16) + ((x 1) / (2 : ℚ)) + (-2 : ℚ)))
def Predicate22 (x : ℕ → ℚ) : Prop := (((x 19) + (x 14)) ≤ ((x 16) + ((((x 9) + (x 1)) - (x 13)) / (2 : ℚ)) + (-((x 12) / (4 : ℚ))) + (-((7 : ℚ) / (4 : ℚ)))))
def Predicate23 (x : ℕ → ℚ) : Prop := (((4 : ℚ) * (x 21)) ≤ (((4 : ℚ) * (x 12)) - (4 : ℚ)))
def Predicate24 (x : ℕ → ℚ) : Prop := (((4 : ℚ) * (x 21)) ≤ ((x 9) + (-(x 8)) + ((2 : ℚ) * (x 12)) + (-2 : ℚ)))
def Predicate25 (x : ℕ → ℚ) : Prop := ((x 11) ≤ (((2 : ℚ) * (x 13)) + ((2 : ℚ) * (x 12)) + (-2 : ℚ)))
def Predicate26 (x : ℕ → ℚ) : Prop := ((((((((139834994 : ℚ) + ((-(1 : ℚ)) * (x 2))) + ((-(560 : ℚ)) * (x 4))) + ((-(560 : ℚ)) * (x 5))) + ((11040 : ℚ) * (x 6))) + ((-(560 : ℚ)) * (x 7))) < (0 : ℚ)))
def Predicate27 (x : ℕ → ℚ) : Prop := ((((((((-(982579823699215850898762 : ℚ)) + ((177898585300154348 : ℚ) * (x 2))) + ((482751154800452556 : ℚ) * (x 4))) + ((241367809125138856 : ℚ) * (x 5))) + ((-(192309215935519136 : ℚ)) * (x 6))) + ((582159056360 : ℚ) * (x 7))) ≤ (0 : ℚ)))
def Predicate28 (x : ℕ → ℚ) : Prop := ((((((((-(982569771645058403211498 : ℚ)) + ((177898567021214546 : ℚ) * (x 2))) + ((482752056481741874 : ℚ) * (x 4))) + ((241368735608200274 : ℚ) * (x 5))) + ((-(192267887665847912 : ℚ)) * (x 6))) + ((1533442233680 : ℚ) * (x 7))) ≤ (0 : ℚ)))
def Predicate29 (x : ℕ → ℚ) : Prop := ((((((((-(1965159646398845193155870 : ℚ)) + ((355797170419329094 : ℚ) * (x 2))) + ((965502309109797310 : ℚ) * (x 4))) + ((482735618004732010 : ℚ) * (x 5))) + ((-(384618431675400568 : ℚ)) * (x 6))) + ((1164318112720 : ℚ) * (x 7))) ≤ (0 : ℚ)))
def Predicate30 (x : ℕ → ℚ) : Prop := ((((((((-(1965139542290530297781342 : ℚ)) + ((355797133861449490 : ℚ) * (x 2))) + ((965504112472375946 : ℚ) * (x 4))) + ((482737470970854846 : ℚ) * (x 5))) + ((-(384535775136058120 : ℚ)) * (x 6))) + ((3066884467360 : ℚ) * (x 7))) ≤ (0 : ℚ)))
def Predicate31 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 19)) + (x 15) + (1 : ℚ)) ≤ ((x 8) + (x 9)))
def Predicate32 (x : ℕ → ℚ) : Prop := ((x 11) ≤ (x 10))
def Predicate33 (x : ℕ → ℚ) : Prop := ((x 11) ≤ (((2 : ℚ) * (x 8)) + ((4 : ℚ) * (x 14))))
def Predicate34 (x : ℕ → ℚ) : Prop := ((0 : ℚ) ≤ (x 16))
def Predicate35 (x : ℕ → ℚ) : Prop := ((0 : ℚ) ≤ (x 17))
def Predicate36 (x : ℕ → ℚ) : Prop := ((0 : ℚ) ≤ (x 22))
def Predicate37 (x : ℕ → ℚ) : Prop := ((0 : ℚ) ≤ (x 1))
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
  row13 : Predicate13 x
  row14 : Predicate14 x
  row15 : Predicate15 x
  row16 : Predicate16 x
  row17 : Predicate17 x
  row31 : Predicate31 x
def PriceFailure (x : ℕ → ℚ) : Prop := Predicate18 x ∨ Predicate26 x ∨ Predicate27 x ∨ Predicate28 x ∨ Predicate29 x ∨ Predicate30 x
def CompanionUpper (x : ℕ → ℚ) : Prop := Predicate19 x ∨ Predicate25 x
def FourthUpper (x : ℕ → ℚ) : Prop := Predicate20 x ∨ Predicate23 x ∨ Predicate24 x
def FirstPlaneUpper (x : ℕ → ℚ) : Prop := Predicate21 x ∨ Predicate22 x
def PolarUpper (x : ℕ → ℚ) : Prop := Predicate32 x ∨ Predicate33 x
theorem price_failure_extended {x : ℕ→ℚ} {wf n₀ n₁ n₃ e : ℤ}
    (w : x 2=wf) (a : x 4=n₀) (b : x 5=n₁) (c : x 6=n₃) (d : x 7=e)
    (no : ¬B6412H16Total.EncodedPass wf n₀ n₁ n₃ e) : PriceFailure x := by
  by_contra h; apply no; unfold PriceFailure at h; push_neg at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  unfold Predicate18 at h₁; unfold Predicate26 at h₂; unfold Predicate27 at h₃; unfold Predicate28 at h₄; unfold Predicate29 at h₅; unfold Predicate30 at h₆
  rw [a,b,c,d] at h₁; rw [w,a,b,c,d] at h₂ h₃ h₄ h₅ h₆
  refine ⟨(Int.cast_nonneg_iff (R := ℚ)).mp (by push_cast; linarith only [h₁]), (Int.cast_nonneg_iff (R := ℚ)).mp (by push_cast; linarith only [h₂]), ?_⟩
  intro q hq upper; apply (Int.cast_pos (R := ℚ)).mp
  rcases hq with rfl|rfl <;> cases upper <;> norm_num [B6412H16Total.encodedMargin] <;> push_cast <;> linarith only [h₃,h₄,h₅,h₆]
private theorem cut6419_0 (x : ℕ → ℚ) (h2 : Predicate2 x) (h4 : Predicate4 x) (h6 : Predicate6 x) (h7 : Predicate7 x) (h37 : Predicate37 x) (h113 : flatWronskian.Predicate13 x) : False := by
  unfold Predicate2 at h2; unfold Predicate4 at h4; unfold Predicate6 at h6; unfold Predicate7 at h7; unfold Predicate37 at h37; unfold flatWronskian.Predicate13 at h113
  linarith only [h2, h4, h6, h7, h37, h113]

private theorem cut6419_1 (x : ℕ → ℚ) (h2 : Predicate2 x) (h4 : Predicate4 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h7 : Predicate7 x) (h37 : Predicate37 x) (h118 : flatWronskian.Predicate18 x) : False := by
  unfold Predicate2 at h2; unfold Predicate4 at h4; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate7 at h7; unfold Predicate37 at h37; unfold flatWronskian.Predicate18 at h118
  linarith only [h2, h4, h5, h6, h7, h37, h118]

private theorem cut6419_2 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate3 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h9 : Predicate9 x) (h10 : Predicate10 x) (h11 : Predicate11 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h17 : Predicate17 x) (h19 : Predicate19 x) (h20 : Predicate20 x) (h31 : Predicate31 x) (h119 : flatWronskian.Predicate19 x) : False := by
  unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate3 at h3; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate9 at h9; unfold Predicate10 at h10; unfold Predicate11 at h11; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate17 at h17; unfold Predicate19 at h19; unfold Predicate20 at h20; unfold Predicate31 at h31; unfold flatWronskian.Predicate19 at h119
  linarith only [h0, h1, h2, h3, h5, h6, h9, h10, h11, h14, h15, h17, h19, h20, h31, h119]

private theorem cut6419_3 (x : ℕ → ℚ) (h0 : Predicate0 x) (h2 : Predicate2 x) (h4 : Predicate4 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h8 : Predicate8 x) (h9 : Predicate9 x) (h10 : Predicate10 x) (h11 : Predicate11 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h17 : Predicate17 x) (h18 : Predicate18 x) (h19 : Predicate19 x) (h23 : Predicate23 x) (h31 : Predicate31 x) (h119 : flatWronskian.Predicate19 x) : False := by
  unfold Predicate0 at h0; unfold Predicate2 at h2; unfold Predicate4 at h4; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate8 at h8; unfold Predicate9 at h9; unfold Predicate10 at h10; unfold Predicate11 at h11; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate17 at h17; unfold Predicate18 at h18; unfold Predicate19 at h19; unfold Predicate23 at h23; unfold Predicate31 at h31; unfold flatWronskian.Predicate19 at h119
  linarith only [h0, h2, h4, h5, h6, h8, h9, h10, h11, h14, h15, h17, h18, h19, h23, h31, h119]

private theorem cut6419_4 (x : ℕ → ℚ) (h0 : Predicate0 x) (h2 : Predicate2 x) (h4 : Predicate4 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h9 : Predicate9 x) (h10 : Predicate10 x) (h11 : Predicate11 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h17 : Predicate17 x) (h18 : Predicate18 x) (h19 : Predicate19 x) (h24 : Predicate24 x) (h31 : Predicate31 x) (h119 : flatWronskian.Predicate19 x) : False := by
  unfold Predicate0 at h0; unfold Predicate2 at h2; unfold Predicate4 at h4; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate9 at h9; unfold Predicate10 at h10; unfold Predicate11 at h11; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate17 at h17; unfold Predicate18 at h18; unfold Predicate19 at h19; unfold Predicate24 at h24; unfold Predicate31 at h31; unfold flatWronskian.Predicate19 at h119
  linarith only [h0, h2, h4, h5, h6, h9, h10, h11, h14, h15, h17, h18, h19, h24, h31, h119]

private theorem cut6419_5 (x : ℕ → ℚ) (h0 : Predicate0 x) (h2 : Predicate2 x) (h4 : Predicate4 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h9 : Predicate9 x) (h10 : Predicate10 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h17 : Predicate17 x) (h18 : Predicate18 x) (h20 : Predicate20 x) (h25 : Predicate25 x) (h31 : Predicate31 x) (h119 : flatWronskian.Predicate19 x) : False := by
  unfold Predicate0 at h0; unfold Predicate2 at h2; unfold Predicate4 at h4; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate9 at h9; unfold Predicate10 at h10; unfold Predicate11 at h11; unfold Predicate12 at h12; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate17 at h17; unfold Predicate18 at h18; unfold Predicate20 at h20; unfold Predicate25 at h25; unfold Predicate31 at h31; unfold flatWronskian.Predicate19 at h119
  linarith only [h0, h2, h4, h5, h6, h9, h10, h11, h12, h14, h15, h17, h18, h20, h25, h31, h119]

private theorem cut6419_6 (x : ℕ → ℚ) (h0 : Predicate0 x) (h2 : Predicate2 x) (h4 : Predicate4 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h8 : Predicate8 x) (h9 : Predicate9 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h13 : Predicate13 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h16 : Predicate16 x) (h17 : Predicate17 x) (h18 : Predicate18 x) (h21 : Predicate21 x) (h23 : Predicate23 x) (h25 : Predicate25 x) (h31 : Predicate31 x) (h119 : flatWronskian.Predicate19 x) : False := by
  unfold Predicate0 at h0; unfold Predicate2 at h2; unfold Predicate4 at h4; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate8 at h8; unfold Predicate9 at h9; unfold Predicate11 at h11; unfold Predicate12 at h12; unfold Predicate13 at h13; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate16 at h16; unfold Predicate17 at h17; unfold Predicate18 at h18; unfold Predicate21 at h21; unfold Predicate23 at h23; unfold Predicate25 at h25; unfold Predicate31 at h31; unfold flatWronskian.Predicate19 at h119
  linarith only [h0, h2, h4, h5, h6, h8, h9, h11, h12, h13, h14, h15, h16, h17, h18, h21, h23, h25, h31, h119]

private theorem cut6419_7 (x : ℕ → ℚ) (h0 : Predicate0 x) (h2 : Predicate2 x) (h4 : Predicate4 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h8 : Predicate8 x) (h9 : Predicate9 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h13 : Predicate13 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h16 : Predicate16 x) (h17 : Predicate17 x) (h18 : Predicate18 x) (h22 : Predicate22 x) (h23 : Predicate23 x) (h25 : Predicate25 x) (h31 : Predicate31 x) (h119 : flatWronskian.Predicate19 x) : False := by
  unfold Predicate0 at h0; unfold Predicate2 at h2; unfold Predicate4 at h4; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate8 at h8; unfold Predicate9 at h9; unfold Predicate11 at h11; unfold Predicate12 at h12; unfold Predicate13 at h13; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate16 at h16; unfold Predicate17 at h17; unfold Predicate18 at h18; unfold Predicate22 at h22; unfold Predicate23 at h23; unfold Predicate25 at h25; unfold Predicate31 at h31; unfold flatWronskian.Predicate19 at h119
  linarith only [h0, h2, h4, h5, h6, h8, h9, h11, h12, h13, h14, h15, h16, h17, h18, h22, h23, h25, h31, h119]

private theorem cut6419_8 (x : ℕ → ℚ) (h0 : Predicate0 x) (h2 : Predicate2 x) (h4 : Predicate4 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h9 : Predicate9 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h17 : Predicate17 x) (h18 : Predicate18 x) (h24 : Predicate24 x) (h25 : Predicate25 x) (h31 : Predicate31 x) (h119 : flatWronskian.Predicate19 x) : False := by
  unfold Predicate0 at h0; unfold Predicate2 at h2; unfold Predicate4 at h4; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate9 at h9; unfold Predicate11 at h11; unfold Predicate12 at h12; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate17 at h17; unfold Predicate18 at h18; unfold Predicate24 at h24; unfold Predicate25 at h25; unfold Predicate31 at h31; unfold flatWronskian.Predicate19 at h119
  linarith only [h0, h2, h4, h5, h6, h9, h11, h12, h14, h15, h17, h18, h24, h25, h31, h119]

private theorem cut6419_9 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h9 : Predicate9 x) (h10 : Predicate10 x) (h11 : Predicate11 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h17 : Predicate17 x) (h19 : Predicate19 x) (h20 : Predicate20 x) (h26 : Predicate26 x) (h31 : Predicate31 x) (h119 : flatWronskian.Predicate19 x) : False := by
  unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate9 at h9; unfold Predicate10 at h10; unfold Predicate11 at h11; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate17 at h17; unfold Predicate19 at h19; unfold Predicate20 at h20; unfold Predicate26 at h26; unfold Predicate31 at h31; unfold flatWronskian.Predicate19 at h119
  linarith only [h0, h1, h2, h5, h6, h9, h10, h11, h14, h15, h17, h19, h20, h26, h31, h119]

private theorem cut6419_10 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate3 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h8 : Predicate8 x) (h9 : Predicate9 x) (h10 : Predicate10 x) (h11 : Predicate11 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h17 : Predicate17 x) (h19 : Predicate19 x) (h23 : Predicate23 x) (h31 : Predicate31 x) (h119 : flatWronskian.Predicate19 x) : False := by
  unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate3 at h3; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate8 at h8; unfold Predicate9 at h9; unfold Predicate10 at h10; unfold Predicate11 at h11; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate17 at h17; unfold Predicate19 at h19; unfold Predicate23 at h23; unfold Predicate31 at h31; unfold flatWronskian.Predicate19 at h119
  linarith only [h0, h1, h2, h3, h5, h6, h8, h9, h10, h11, h14, h15, h17, h19, h23, h31, h119]

private theorem cut6419_11 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate3 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h9 : Predicate9 x) (h10 : Predicate10 x) (h11 : Predicate11 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h17 : Predicate17 x) (h19 : Predicate19 x) (h24 : Predicate24 x) (h31 : Predicate31 x) (h119 : flatWronskian.Predicate19 x) : False := by
  unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate3 at h3; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate9 at h9; unfold Predicate10 at h10; unfold Predicate11 at h11; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate17 at h17; unfold Predicate19 at h19; unfold Predicate24 at h24; unfold Predicate31 at h31; unfold flatWronskian.Predicate19 at h119
  linarith only [h0, h1, h2, h3, h5, h6, h9, h10, h11, h14, h15, h17, h19, h24, h31, h119]

private theorem cut6419_12 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h9 : Predicate9 x) (h10 : Predicate10 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h17 : Predicate17 x) (h20 : Predicate20 x) (h25 : Predicate25 x) (h26 : Predicate26 x) (h31 : Predicate31 x) (h119 : flatWronskian.Predicate19 x) : False := by
  unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate9 at h9; unfold Predicate10 at h10; unfold Predicate11 at h11; unfold Predicate12 at h12; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate17 at h17; unfold Predicate20 at h20; unfold Predicate25 at h25; unfold Predicate26 at h26; unfold Predicate31 at h31; unfold flatWronskian.Predicate19 at h119
  linarith only [h0, h1, h2, h5, h6, h9, h10, h11, h12, h14, h15, h17, h20, h25, h26, h31, h119]

private theorem cut6419_13 (x : ℕ → ℚ) (h0 : Predicate0 x) (h2 : Predicate2 x) (h4 : Predicate4 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h8 : Predicate8 x) (h9 : Predicate9 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h13 : Predicate13 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h16 : Predicate16 x) (h17 : Predicate17 x) (h21 : Predicate21 x) (h23 : Predicate23 x) (h25 : Predicate25 x) (h26 : Predicate26 x) (h31 : Predicate31 x) (h119 : flatWronskian.Predicate19 x) : False := by
  unfold Predicate0 at h0; unfold Predicate2 at h2; unfold Predicate4 at h4; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate8 at h8; unfold Predicate9 at h9; unfold Predicate11 at h11; unfold Predicate12 at h12; unfold Predicate13 at h13; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate16 at h16; unfold Predicate17 at h17; unfold Predicate21 at h21; unfold Predicate23 at h23; unfold Predicate25 at h25; unfold Predicate26 at h26; unfold Predicate31 at h31; unfold flatWronskian.Predicate19 at h119
  linarith only [h0, h2, h4, h5, h6, h8, h9, h11, h12, h13, h14, h15, h16, h17, h21, h23, h25, h26, h31, h119]

private theorem cut6419_14 (x : ℕ → ℚ) (h0 : Predicate0 x) (h2 : Predicate2 x) (h4 : Predicate4 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h8 : Predicate8 x) (h9 : Predicate9 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h13 : Predicate13 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h16 : Predicate16 x) (h17 : Predicate17 x) (h22 : Predicate22 x) (h23 : Predicate23 x) (h25 : Predicate25 x) (h26 : Predicate26 x) (h31 : Predicate31 x) (h119 : flatWronskian.Predicate19 x) : False := by
  unfold Predicate0 at h0; unfold Predicate2 at h2; unfold Predicate4 at h4; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate8 at h8; unfold Predicate9 at h9; unfold Predicate11 at h11; unfold Predicate12 at h12; unfold Predicate13 at h13; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate16 at h16; unfold Predicate17 at h17; unfold Predicate22 at h22; unfold Predicate23 at h23; unfold Predicate25 at h25; unfold Predicate26 at h26; unfold Predicate31 at h31; unfold flatWronskian.Predicate19 at h119
  linarith only [h0, h2, h4, h5, h6, h8, h9, h11, h12, h13, h14, h15, h16, h17, h22, h23, h25, h26, h31, h119]

private theorem cut6419_15 (x : ℕ → ℚ) (h0 : Predicate0 x) (h2 : Predicate2 x) (h4 : Predicate4 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h9 : Predicate9 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h17 : Predicate17 x) (h24 : Predicate24 x) (h25 : Predicate25 x) (h26 : Predicate26 x) (h31 : Predicate31 x) (h119 : flatWronskian.Predicate19 x) : False := by
  unfold Predicate0 at h0; unfold Predicate2 at h2; unfold Predicate4 at h4; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate9 at h9; unfold Predicate11 at h11; unfold Predicate12 at h12; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate17 at h17; unfold Predicate24 at h24; unfold Predicate25 at h25; unfold Predicate26 at h26; unfold Predicate31 at h31; unfold flatWronskian.Predicate19 at h119
  linarith only [h0, h2, h4, h5, h6, h9, h11, h12, h14, h15, h17, h24, h25, h26, h31, h119]

private theorem cut6419_16 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate3 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h9 : Predicate9 x) (h10 : Predicate10 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h17 : Predicate17 x) (h20 : Predicate20 x) (h25 : Predicate25 x) (h27 : Predicate27 x) (h31 : Predicate31 x) : False := by
  unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate3 at h3; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate9 at h9; unfold Predicate10 at h10; unfold Predicate11 at h11; unfold Predicate12 at h12; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate17 at h17; unfold Predicate20 at h20; unfold Predicate25 at h25; unfold Predicate27 at h27; unfold Predicate31 at h31
  linarith only [h0, h1, h2, h3, h5, h6, h9, h10, h11, h12, h14, h15, h17, h20, h25, h27, h31]

private theorem cut6419_17 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate3 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h8 : Predicate8 x) (h9 : Predicate9 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h13 : Predicate13 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h16 : Predicate16 x) (h17 : Predicate17 x) (h21 : Predicate21 x) (h23 : Predicate23 x) (h25 : Predicate25 x) (h27 : Predicate27 x) (h31 : Predicate31 x) : False := by
  unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate3 at h3; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate8 at h8; unfold Predicate9 at h9; unfold Predicate11 at h11; unfold Predicate12 at h12; unfold Predicate13 at h13; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate16 at h16; unfold Predicate17 at h17; unfold Predicate21 at h21; unfold Predicate23 at h23; unfold Predicate25 at h25; unfold Predicate27 at h27; unfold Predicate31 at h31
  linarith only [h0, h1, h2, h3, h5, h6, h8, h9, h11, h12, h13, h14, h15, h16, h17, h21, h23, h25, h27, h31]

private theorem cut6419_18 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate3 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h8 : Predicate8 x) (h9 : Predicate9 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h13 : Predicate13 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h16 : Predicate16 x) (h17 : Predicate17 x) (h22 : Predicate22 x) (h23 : Predicate23 x) (h25 : Predicate25 x) (h27 : Predicate27 x) (h31 : Predicate31 x) : False := by
  unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate3 at h3; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate8 at h8; unfold Predicate9 at h9; unfold Predicate11 at h11; unfold Predicate12 at h12; unfold Predicate13 at h13; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate16 at h16; unfold Predicate17 at h17; unfold Predicate22 at h22; unfold Predicate23 at h23; unfold Predicate25 at h25; unfold Predicate27 at h27; unfold Predicate31 at h31
  linarith only [h0, h1, h2, h3, h5, h6, h8, h9, h11, h12, h13, h14, h15, h16, h17, h22, h23, h25, h27, h31]

private theorem cut6419_19 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate3 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h9 : Predicate9 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h17 : Predicate17 x) (h24 : Predicate24 x) (h25 : Predicate25 x) (h27 : Predicate27 x) (h31 : Predicate31 x) : False := by
  unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate3 at h3; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate9 at h9; unfold Predicate11 at h11; unfold Predicate12 at h12; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate17 at h17; unfold Predicate24 at h24; unfold Predicate25 at h25; unfold Predicate27 at h27; unfold Predicate31 at h31
  linarith only [h0, h1, h2, h3, h5, h6, h9, h11, h12, h14, h15, h17, h24, h25, h27, h31]

private theorem cut6419_20 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate3 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h9 : Predicate9 x) (h10 : Predicate10 x) (h11 : Predicate11 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h17 : Predicate17 x) (h19 : Predicate19 x) (h20 : Predicate20 x) (h28 : Predicate28 x) (h31 : Predicate31 x) : False := by
  unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate3 at h3; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate9 at h9; unfold Predicate10 at h10; unfold Predicate11 at h11; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate17 at h17; unfold Predicate19 at h19; unfold Predicate20 at h20; unfold Predicate28 at h28; unfold Predicate31 at h31
  linarith only [h0, h1, h2, h3, h5, h6, h9, h10, h11, h14, h15, h17, h19, h20, h28, h31]

private theorem cut6419_21 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate3 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h9 : Predicate9 x) (h10 : Predicate10 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h17 : Predicate17 x) (h20 : Predicate20 x) (h25 : Predicate25 x) (h28 : Predicate28 x) (h31 : Predicate31 x) : False := by
  unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate3 at h3; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate9 at h9; unfold Predicate10 at h10; unfold Predicate11 at h11; unfold Predicate12 at h12; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate17 at h17; unfold Predicate20 at h20; unfold Predicate25 at h25; unfold Predicate28 at h28; unfold Predicate31 at h31
  linarith only [h0, h1, h2, h3, h5, h6, h9, h10, h11, h12, h14, h15, h17, h20, h25, h28, h31]

private theorem cut6419_22 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate3 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h8 : Predicate8 x) (h9 : Predicate9 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h13 : Predicate13 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h16 : Predicate16 x) (h17 : Predicate17 x) (h21 : Predicate21 x) (h23 : Predicate23 x) (h25 : Predicate25 x) (h28 : Predicate28 x) (h31 : Predicate31 x) : False := by
  unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate3 at h3; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate8 at h8; unfold Predicate9 at h9; unfold Predicate11 at h11; unfold Predicate12 at h12; unfold Predicate13 at h13; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate16 at h16; unfold Predicate17 at h17; unfold Predicate21 at h21; unfold Predicate23 at h23; unfold Predicate25 at h25; unfold Predicate28 at h28; unfold Predicate31 at h31
  linarith only [h0, h1, h2, h3, h5, h6, h8, h9, h11, h12, h13, h14, h15, h16, h17, h21, h23, h25, h28, h31]

private theorem cut6419_23 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate3 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h8 : Predicate8 x) (h9 : Predicate9 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h13 : Predicate13 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h16 : Predicate16 x) (h17 : Predicate17 x) (h22 : Predicate22 x) (h23 : Predicate23 x) (h25 : Predicate25 x) (h28 : Predicate28 x) (h31 : Predicate31 x) : False := by
  unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate3 at h3; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate8 at h8; unfold Predicate9 at h9; unfold Predicate11 at h11; unfold Predicate12 at h12; unfold Predicate13 at h13; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate16 at h16; unfold Predicate17 at h17; unfold Predicate22 at h22; unfold Predicate23 at h23; unfold Predicate25 at h25; unfold Predicate28 at h28; unfold Predicate31 at h31
  linarith only [h0, h1, h2, h3, h5, h6, h8, h9, h11, h12, h13, h14, h15, h16, h17, h22, h23, h25, h28, h31]

private theorem cut6419_24 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate3 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h9 : Predicate9 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h17 : Predicate17 x) (h24 : Predicate24 x) (h25 : Predicate25 x) (h28 : Predicate28 x) (h31 : Predicate31 x) : False := by
  unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate3 at h3; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate9 at h9; unfold Predicate11 at h11; unfold Predicate12 at h12; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate17 at h17; unfold Predicate24 at h24; unfold Predicate25 at h25; unfold Predicate28 at h28; unfold Predicate31 at h31
  linarith only [h0, h1, h2, h3, h5, h6, h9, h11, h12, h14, h15, h17, h24, h25, h28, h31]

private theorem cut6419_25 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate3 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h9 : Predicate9 x) (h10 : Predicate10 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h17 : Predicate17 x) (h20 : Predicate20 x) (h25 : Predicate25 x) (h29 : Predicate29 x) (h31 : Predicate31 x) : False := by
  unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate3 at h3; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate9 at h9; unfold Predicate10 at h10; unfold Predicate11 at h11; unfold Predicate12 at h12; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate17 at h17; unfold Predicate20 at h20; unfold Predicate25 at h25; unfold Predicate29 at h29; unfold Predicate31 at h31
  linarith only [h0, h1, h2, h3, h5, h6, h9, h10, h11, h12, h14, h15, h17, h20, h25, h29, h31]

private theorem cut6419_26 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate3 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h8 : Predicate8 x) (h9 : Predicate9 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h13 : Predicate13 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h16 : Predicate16 x) (h17 : Predicate17 x) (h21 : Predicate21 x) (h23 : Predicate23 x) (h25 : Predicate25 x) (h29 : Predicate29 x) (h31 : Predicate31 x) : False := by
  unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate3 at h3; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate8 at h8; unfold Predicate9 at h9; unfold Predicate11 at h11; unfold Predicate12 at h12; unfold Predicate13 at h13; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate16 at h16; unfold Predicate17 at h17; unfold Predicate21 at h21; unfold Predicate23 at h23; unfold Predicate25 at h25; unfold Predicate29 at h29; unfold Predicate31 at h31
  linarith only [h0, h1, h2, h3, h5, h6, h8, h9, h11, h12, h13, h14, h15, h16, h17, h21, h23, h25, h29, h31]

private theorem cut6419_27 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate3 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h8 : Predicate8 x) (h9 : Predicate9 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h13 : Predicate13 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h16 : Predicate16 x) (h17 : Predicate17 x) (h22 : Predicate22 x) (h23 : Predicate23 x) (h25 : Predicate25 x) (h29 : Predicate29 x) (h31 : Predicate31 x) : False := by
  unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate3 at h3; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate8 at h8; unfold Predicate9 at h9; unfold Predicate11 at h11; unfold Predicate12 at h12; unfold Predicate13 at h13; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate16 at h16; unfold Predicate17 at h17; unfold Predicate22 at h22; unfold Predicate23 at h23; unfold Predicate25 at h25; unfold Predicate29 at h29; unfold Predicate31 at h31
  linarith only [h0, h1, h2, h3, h5, h6, h8, h9, h11, h12, h13, h14, h15, h16, h17, h22, h23, h25, h29, h31]

private theorem cut6419_28 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate3 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h9 : Predicate9 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h17 : Predicate17 x) (h24 : Predicate24 x) (h25 : Predicate25 x) (h29 : Predicate29 x) (h31 : Predicate31 x) : False := by
  unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate3 at h3; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate9 at h9; unfold Predicate11 at h11; unfold Predicate12 at h12; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate17 at h17; unfold Predicate24 at h24; unfold Predicate25 at h25; unfold Predicate29 at h29; unfold Predicate31 at h31
  linarith only [h0, h1, h2, h3, h5, h6, h9, h11, h12, h14, h15, h17, h24, h25, h29, h31]

private theorem cut6419_29 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate3 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h9 : Predicate9 x) (h10 : Predicate10 x) (h11 : Predicate11 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h17 : Predicate17 x) (h19 : Predicate19 x) (h20 : Predicate20 x) (h30 : Predicate30 x) (h31 : Predicate31 x) : False := by
  unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate3 at h3; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate9 at h9; unfold Predicate10 at h10; unfold Predicate11 at h11; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate17 at h17; unfold Predicate19 at h19; unfold Predicate20 at h20; unfold Predicate30 at h30; unfold Predicate31 at h31
  linarith only [h0, h1, h2, h3, h5, h6, h9, h10, h11, h14, h15, h17, h19, h20, h30, h31]

private theorem cut6419_30 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate3 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h8 : Predicate8 x) (h9 : Predicate9 x) (h10 : Predicate10 x) (h11 : Predicate11 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h17 : Predicate17 x) (h19 : Predicate19 x) (h23 : Predicate23 x) (h30 : Predicate30 x) (h31 : Predicate31 x) : False := by
  unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate3 at h3; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate8 at h8; unfold Predicate9 at h9; unfold Predicate10 at h10; unfold Predicate11 at h11; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate17 at h17; unfold Predicate19 at h19; unfold Predicate23 at h23; unfold Predicate30 at h30; unfold Predicate31 at h31
  linarith only [h0, h1, h2, h3, h5, h6, h8, h9, h10, h11, h14, h15, h17, h19, h23, h30, h31]

private theorem cut6419_31 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate3 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h9 : Predicate9 x) (h10 : Predicate10 x) (h11 : Predicate11 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h17 : Predicate17 x) (h19 : Predicate19 x) (h24 : Predicate24 x) (h30 : Predicate30 x) (h31 : Predicate31 x) : False := by
  unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate3 at h3; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate9 at h9; unfold Predicate10 at h10; unfold Predicate11 at h11; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate17 at h17; unfold Predicate19 at h19; unfold Predicate24 at h24; unfold Predicate30 at h30; unfold Predicate31 at h31
  linarith only [h0, h1, h2, h3, h5, h6, h9, h10, h11, h14, h15, h17, h19, h24, h30, h31]

private theorem cut6419_32 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate3 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h9 : Predicate9 x) (h10 : Predicate10 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h17 : Predicate17 x) (h20 : Predicate20 x) (h25 : Predicate25 x) (h30 : Predicate30 x) (h31 : Predicate31 x) : False := by
  unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate3 at h3; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate9 at h9; unfold Predicate10 at h10; unfold Predicate11 at h11; unfold Predicate12 at h12; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate17 at h17; unfold Predicate20 at h20; unfold Predicate25 at h25; unfold Predicate30 at h30; unfold Predicate31 at h31
  linarith only [h0, h1, h2, h3, h5, h6, h9, h10, h11, h12, h14, h15, h17, h20, h25, h30, h31]

private theorem cut6419_33 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate3 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h8 : Predicate8 x) (h9 : Predicate9 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h13 : Predicate13 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h16 : Predicate16 x) (h17 : Predicate17 x) (h21 : Predicate21 x) (h23 : Predicate23 x) (h25 : Predicate25 x) (h30 : Predicate30 x) (h31 : Predicate31 x) : False := by
  unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate3 at h3; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate8 at h8; unfold Predicate9 at h9; unfold Predicate11 at h11; unfold Predicate12 at h12; unfold Predicate13 at h13; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate16 at h16; unfold Predicate17 at h17; unfold Predicate21 at h21; unfold Predicate23 at h23; unfold Predicate25 at h25; unfold Predicate30 at h30; unfold Predicate31 at h31
  linarith only [h0, h1, h2, h3, h5, h6, h8, h9, h11, h12, h13, h14, h15, h16, h17, h21, h23, h25, h30, h31]

private theorem cut6419_34 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate3 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h8 : Predicate8 x) (h9 : Predicate9 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h13 : Predicate13 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h16 : Predicate16 x) (h17 : Predicate17 x) (h22 : Predicate22 x) (h23 : Predicate23 x) (h25 : Predicate25 x) (h30 : Predicate30 x) (h31 : Predicate31 x) : False := by
  unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate3 at h3; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate8 at h8; unfold Predicate9 at h9; unfold Predicate11 at h11; unfold Predicate12 at h12; unfold Predicate13 at h13; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate16 at h16; unfold Predicate17 at h17; unfold Predicate22 at h22; unfold Predicate23 at h23; unfold Predicate25 at h25; unfold Predicate30 at h30; unfold Predicate31 at h31
  linarith only [h0, h1, h2, h3, h5, h6, h8, h9, h11, h12, h13, h14, h15, h16, h17, h22, h23, h25, h30, h31]

private theorem cut6419_35 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate3 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h9 : Predicate9 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h17 : Predicate17 x) (h24 : Predicate24 x) (h25 : Predicate25 x) (h30 : Predicate30 x) (h31 : Predicate31 x) : False := by
  unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate3 at h3; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate9 at h9; unfold Predicate11 at h11; unfold Predicate12 at h12; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate17 at h17; unfold Predicate24 at h24; unfold Predicate25 at h25; unfold Predicate30 at h30; unfold Predicate31 at h31
  linarith only [h0, h1, h2, h3, h5, h6, h9, h11, h12, h14, h15, h17, h24, h25, h30, h31]

private theorem cut6419_36 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate3 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h9 : Predicate9 x) (h10 : Predicate10 x) (h11 : Predicate11 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h17 : Predicate17 x) (h19 : Predicate19 x) (h20 : Predicate20 x) (h31 : Predicate31 x) (h120 : flatWronskian.Predicate20 x) : False := by
  unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate3 at h3; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate9 at h9; unfold Predicate10 at h10; unfold Predicate11 at h11; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate17 at h17; unfold Predicate19 at h19; unfold Predicate20 at h20; unfold Predicate31 at h31; unfold flatWronskian.Predicate20 at h120
  linarith only [h0, h1, h2, h3, h5, h6, h9, h10, h11, h14, h15, h17, h19, h20, h31, h120]

private theorem cut6419_37 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h8 : Predicate8 x) (h9 : Predicate9 x) (h10 : Predicate10 x) (h11 : Predicate11 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h17 : Predicate17 x) (h18 : Predicate18 x) (h19 : Predicate19 x) (h23 : Predicate23 x) (h31 : Predicate31 x) (h120 : flatWronskian.Predicate20 x) : False := by
  unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate8 at h8; unfold Predicate9 at h9; unfold Predicate10 at h10; unfold Predicate11 at h11; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate17 at h17; unfold Predicate18 at h18; unfold Predicate19 at h19; unfold Predicate23 at h23; unfold Predicate31 at h31; unfold flatWronskian.Predicate20 at h120
  linarith only [h0, h1, h2, h5, h6, h8, h9, h10, h11, h14, h15, h17, h18, h19, h23, h31, h120]

private theorem cut6419_38 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate3 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h9 : Predicate9 x) (h10 : Predicate10 x) (h11 : Predicate11 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h17 : Predicate17 x) (h19 : Predicate19 x) (h24 : Predicate24 x) (h31 : Predicate31 x) (h120 : flatWronskian.Predicate20 x) : False := by
  unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate3 at h3; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate9 at h9; unfold Predicate10 at h10; unfold Predicate11 at h11; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate17 at h17; unfold Predicate19 at h19; unfold Predicate24 at h24; unfold Predicate31 at h31; unfold flatWronskian.Predicate20 at h120
  linarith only [h0, h1, h2, h3, h5, h6, h9, h10, h11, h14, h15, h17, h19, h24, h31, h120]

private theorem cut6419_39 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h9 : Predicate9 x) (h10 : Predicate10 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h17 : Predicate17 x) (h18 : Predicate18 x) (h20 : Predicate20 x) (h25 : Predicate25 x) (h31 : Predicate31 x) (h120 : flatWronskian.Predicate20 x) : False := by
  unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate9 at h9; unfold Predicate10 at h10; unfold Predicate11 at h11; unfold Predicate12 at h12; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate17 at h17; unfold Predicate18 at h18; unfold Predicate20 at h20; unfold Predicate25 at h25; unfold Predicate31 at h31; unfold flatWronskian.Predicate20 at h120
  linarith only [h0, h1, h2, h5, h6, h9, h10, h11, h12, h14, h15, h17, h18, h20, h25, h31, h120]

private theorem cut6419_40 (x : ℕ → ℚ) (h0 : Predicate0 x) (h2 : Predicate2 x) (h4 : Predicate4 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h10 : Predicate10 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h13 : Predicate13 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h16 : Predicate16 x) (h17 : Predicate17 x) (h18 : Predicate18 x) (h21 : Predicate21 x) (h23 : Predicate23 x) (h25 : Predicate25 x) (h120 : flatWronskian.Predicate20 x) : False := by
  unfold Predicate0 at h0; unfold Predicate2 at h2; unfold Predicate4 at h4; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate10 at h10; unfold Predicate11 at h11; unfold Predicate12 at h12; unfold Predicate13 at h13; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate16 at h16; unfold Predicate17 at h17; unfold Predicate18 at h18; unfold Predicate21 at h21; unfold Predicate23 at h23; unfold Predicate25 at h25; unfold flatWronskian.Predicate20 at h120
  linarith only [h0, h2, h4, h5, h6, h10, h11, h12, h13, h14, h15, h16, h17, h18, h21, h23, h25, h120]

private theorem cut6419_41 (x : ℕ → ℚ) (h0 : Predicate0 x) (h2 : Predicate2 x) (h4 : Predicate4 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h8 : Predicate8 x) (h9 : Predicate9 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h13 : Predicate13 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h16 : Predicate16 x) (h17 : Predicate17 x) (h18 : Predicate18 x) (h22 : Predicate22 x) (h23 : Predicate23 x) (h25 : Predicate25 x) (h31 : Predicate31 x) (h120 : flatWronskian.Predicate20 x) : False := by
  unfold Predicate0 at h0; unfold Predicate2 at h2; unfold Predicate4 at h4; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate8 at h8; unfold Predicate9 at h9; unfold Predicate11 at h11; unfold Predicate12 at h12; unfold Predicate13 at h13; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate16 at h16; unfold Predicate17 at h17; unfold Predicate18 at h18; unfold Predicate22 at h22; unfold Predicate23 at h23; unfold Predicate25 at h25; unfold Predicate31 at h31; unfold flatWronskian.Predicate20 at h120
  linarith only [h0, h2, h4, h5, h6, h8, h9, h11, h12, h13, h14, h15, h16, h17, h18, h22, h23, h25, h31, h120]

private theorem cut6419_42 (x : ℕ → ℚ) (h0 : Predicate0 x) (h2 : Predicate2 x) (h4 : Predicate4 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h9 : Predicate9 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h17 : Predicate17 x) (h18 : Predicate18 x) (h24 : Predicate24 x) (h25 : Predicate25 x) (h31 : Predicate31 x) (h120 : flatWronskian.Predicate20 x) : False := by
  unfold Predicate0 at h0; unfold Predicate2 at h2; unfold Predicate4 at h4; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate9 at h9; unfold Predicate11 at h11; unfold Predicate12 at h12; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate17 at h17; unfold Predicate18 at h18; unfold Predicate24 at h24; unfold Predicate25 at h25; unfold Predicate31 at h31; unfold flatWronskian.Predicate20 at h120
  linarith only [h0, h2, h4, h5, h6, h9, h11, h12, h14, h15, h17, h18, h24, h25, h31, h120]

private theorem cut6419_43 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate3 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h8 : Predicate8 x) (h9 : Predicate9 x) (h10 : Predicate10 x) (h11 : Predicate11 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h17 : Predicate17 x) (h19 : Predicate19 x) (h23 : Predicate23 x) (h31 : Predicate31 x) (h120 : flatWronskian.Predicate20 x) : False := by
  unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate3 at h3; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate8 at h8; unfold Predicate9 at h9; unfold Predicate10 at h10; unfold Predicate11 at h11; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate17 at h17; unfold Predicate19 at h19; unfold Predicate23 at h23; unfold Predicate31 at h31; unfold flatWronskian.Predicate20 at h120
  linarith only [h0, h1, h2, h3, h5, h6, h8, h9, h10, h11, h14, h15, h17, h19, h23, h31, h120]

private theorem cut6419_44 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h9 : Predicate9 x) (h10 : Predicate10 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h17 : Predicate17 x) (h20 : Predicate20 x) (h25 : Predicate25 x) (h26 : Predicate26 x) (h31 : Predicate31 x) (h120 : flatWronskian.Predicate20 x) : False := by
  unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate9 at h9; unfold Predicate10 at h10; unfold Predicate11 at h11; unfold Predicate12 at h12; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate17 at h17; unfold Predicate20 at h20; unfold Predicate25 at h25; unfold Predicate26 at h26; unfold Predicate31 at h31; unfold flatWronskian.Predicate20 at h120
  linarith only [h0, h1, h2, h5, h6, h9, h10, h11, h12, h14, h15, h17, h20, h25, h26, h31, h120]

private theorem cut6419_45 (x : ℕ → ℚ) (h0 : Predicate0 x) (h2 : Predicate2 x) (h4 : Predicate4 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h8 : Predicate8 x) (h9 : Predicate9 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h13 : Predicate13 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h16 : Predicate16 x) (h17 : Predicate17 x) (h21 : Predicate21 x) (h23 : Predicate23 x) (h25 : Predicate25 x) (h26 : Predicate26 x) (h31 : Predicate31 x) (h120 : flatWronskian.Predicate20 x) : False := by
  unfold Predicate0 at h0; unfold Predicate2 at h2; unfold Predicate4 at h4; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate8 at h8; unfold Predicate9 at h9; unfold Predicate11 at h11; unfold Predicate12 at h12; unfold Predicate13 at h13; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate16 at h16; unfold Predicate17 at h17; unfold Predicate21 at h21; unfold Predicate23 at h23; unfold Predicate25 at h25; unfold Predicate26 at h26; unfold Predicate31 at h31; unfold flatWronskian.Predicate20 at h120
  linarith only [h0, h2, h4, h5, h6, h8, h9, h11, h12, h13, h14, h15, h16, h17, h21, h23, h25, h26, h31, h120]

private theorem cut6419_46 (x : ℕ → ℚ) (h0 : Predicate0 x) (h2 : Predicate2 x) (h4 : Predicate4 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h8 : Predicate8 x) (h9 : Predicate9 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h13 : Predicate13 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h16 : Predicate16 x) (h17 : Predicate17 x) (h22 : Predicate22 x) (h23 : Predicate23 x) (h25 : Predicate25 x) (h26 : Predicate26 x) (h31 : Predicate31 x) (h120 : flatWronskian.Predicate20 x) : False := by
  unfold Predicate0 at h0; unfold Predicate2 at h2; unfold Predicate4 at h4; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate8 at h8; unfold Predicate9 at h9; unfold Predicate11 at h11; unfold Predicate12 at h12; unfold Predicate13 at h13; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate16 at h16; unfold Predicate17 at h17; unfold Predicate22 at h22; unfold Predicate23 at h23; unfold Predicate25 at h25; unfold Predicate26 at h26; unfold Predicate31 at h31; unfold flatWronskian.Predicate20 at h120
  linarith only [h0, h2, h4, h5, h6, h8, h9, h11, h12, h13, h14, h15, h16, h17, h22, h23, h25, h26, h31, h120]

private theorem cut6419_47 (x : ℕ → ℚ) (h0 : Predicate0 x) (h2 : Predicate2 x) (h4 : Predicate4 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h9 : Predicate9 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h17 : Predicate17 x) (h24 : Predicate24 x) (h25 : Predicate25 x) (h26 : Predicate26 x) (h31 : Predicate31 x) (h120 : flatWronskian.Predicate20 x) : False := by
  unfold Predicate0 at h0; unfold Predicate2 at h2; unfold Predicate4 at h4; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate9 at h9; unfold Predicate11 at h11; unfold Predicate12 at h12; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate17 at h17; unfold Predicate24 at h24; unfold Predicate25 at h25; unfold Predicate26 at h26; unfold Predicate31 at h31; unfold flatWronskian.Predicate20 at h120
  linarith only [h0, h2, h4, h5, h6, h9, h11, h12, h14, h15, h17, h24, h25, h26, h31, h120]

private theorem cut6419_48 (x : ℕ → ℚ) (h0 : Predicate0 x) (h2 : Predicate2 x) (h4 : Predicate4 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h9 : Predicate9 x) (h10 : Predicate10 x) (h11 : Predicate11 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h17 : Predicate17 x) (h18 : Predicate18 x) (h19 : Predicate19 x) (h20 : Predicate20 x) (h31 : Predicate31 x) (h121 : flatWronskian.Predicate21 x) : False := by
  unfold Predicate0 at h0; unfold Predicate2 at h2; unfold Predicate4 at h4; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate9 at h9; unfold Predicate10 at h10; unfold Predicate11 at h11; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate17 at h17; unfold Predicate18 at h18; unfold Predicate19 at h19; unfold Predicate20 at h20; unfold Predicate31 at h31; unfold flatWronskian.Predicate21 at h121
  linarith only [h0, h2, h4, h5, h6, h9, h10, h11, h14, h15, h17, h18, h19, h20, h31, h121]

private theorem cut6419_49 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h8 : Predicate8 x) (h9 : Predicate9 x) (h10 : Predicate10 x) (h11 : Predicate11 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h17 : Predicate17 x) (h18 : Predicate18 x) (h19 : Predicate19 x) (h23 : Predicate23 x) (h31 : Predicate31 x) (h121 : flatWronskian.Predicate21 x) : False := by
  unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate8 at h8; unfold Predicate9 at h9; unfold Predicate10 at h10; unfold Predicate11 at h11; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate17 at h17; unfold Predicate18 at h18; unfold Predicate19 at h19; unfold Predicate23 at h23; unfold Predicate31 at h31; unfold flatWronskian.Predicate21 at h121
  linarith only [h0, h1, h2, h5, h6, h8, h9, h10, h11, h14, h15, h17, h18, h19, h23, h31, h121]

private theorem cut6419_50 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate3 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h9 : Predicate9 x) (h10 : Predicate10 x) (h11 : Predicate11 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h17 : Predicate17 x) (h19 : Predicate19 x) (h24 : Predicate24 x) (h31 : Predicate31 x) (h121 : flatWronskian.Predicate21 x) : False := by
  unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate3 at h3; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate9 at h9; unfold Predicate10 at h10; unfold Predicate11 at h11; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate17 at h17; unfold Predicate19 at h19; unfold Predicate24 at h24; unfold Predicate31 at h31; unfold flatWronskian.Predicate21 at h121
  linarith only [h0, h1, h2, h3, h5, h6, h9, h10, h11, h14, h15, h17, h19, h24, h31, h121]

private theorem cut6419_51 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h9 : Predicate9 x) (h10 : Predicate10 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h17 : Predicate17 x) (h18 : Predicate18 x) (h20 : Predicate20 x) (h25 : Predicate25 x) (h31 : Predicate31 x) (h121 : flatWronskian.Predicate21 x) : False := by
  unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate9 at h9; unfold Predicate10 at h10; unfold Predicate11 at h11; unfold Predicate12 at h12; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate17 at h17; unfold Predicate18 at h18; unfold Predicate20 at h20; unfold Predicate25 at h25; unfold Predicate31 at h31; unfold flatWronskian.Predicate21 at h121
  linarith only [h0, h1, h2, h5, h6, h9, h10, h11, h12, h14, h15, h17, h18, h20, h25, h31, h121]

private theorem cut6419_52 (x : ℕ → ℚ) (h0 : Predicate0 x) (h2 : Predicate2 x) (h4 : Predicate4 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h8 : Predicate8 x) (h9 : Predicate9 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h13 : Predicate13 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h16 : Predicate16 x) (h17 : Predicate17 x) (h18 : Predicate18 x) (h21 : Predicate21 x) (h23 : Predicate23 x) (h25 : Predicate25 x) (h31 : Predicate31 x) (h121 : flatWronskian.Predicate21 x) : False := by
  unfold Predicate0 at h0; unfold Predicate2 at h2; unfold Predicate4 at h4; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate8 at h8; unfold Predicate9 at h9; unfold Predicate11 at h11; unfold Predicate12 at h12; unfold Predicate13 at h13; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate16 at h16; unfold Predicate17 at h17; unfold Predicate18 at h18; unfold Predicate21 at h21; unfold Predicate23 at h23; unfold Predicate25 at h25; unfold Predicate31 at h31; unfold flatWronskian.Predicate21 at h121
  linarith only [h0, h2, h4, h5, h6, h8, h9, h11, h12, h13, h14, h15, h16, h17, h18, h21, h23, h25, h31, h121]

private theorem cut6419_53 (x : ℕ → ℚ) (h0 : Predicate0 x) (h2 : Predicate2 x) (h4 : Predicate4 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h8 : Predicate8 x) (h9 : Predicate9 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h13 : Predicate13 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h16 : Predicate16 x) (h17 : Predicate17 x) (h18 : Predicate18 x) (h22 : Predicate22 x) (h23 : Predicate23 x) (h25 : Predicate25 x) (h31 : Predicate31 x) (h121 : flatWronskian.Predicate21 x) : False := by
  unfold Predicate0 at h0; unfold Predicate2 at h2; unfold Predicate4 at h4; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate8 at h8; unfold Predicate9 at h9; unfold Predicate11 at h11; unfold Predicate12 at h12; unfold Predicate13 at h13; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate16 at h16; unfold Predicate17 at h17; unfold Predicate18 at h18; unfold Predicate22 at h22; unfold Predicate23 at h23; unfold Predicate25 at h25; unfold Predicate31 at h31; unfold flatWronskian.Predicate21 at h121
  linarith only [h0, h2, h4, h5, h6, h8, h9, h11, h12, h13, h14, h15, h16, h17, h18, h22, h23, h25, h31, h121]

private theorem cut6419_54 (x : ℕ → ℚ) (h0 : Predicate0 x) (h2 : Predicate2 x) (h4 : Predicate4 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h9 : Predicate9 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h17 : Predicate17 x) (h18 : Predicate18 x) (h24 : Predicate24 x) (h25 : Predicate25 x) (h31 : Predicate31 x) (h121 : flatWronskian.Predicate21 x) : False := by
  unfold Predicate0 at h0; unfold Predicate2 at h2; unfold Predicate4 at h4; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate9 at h9; unfold Predicate11 at h11; unfold Predicate12 at h12; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate17 at h17; unfold Predicate18 at h18; unfold Predicate24 at h24; unfold Predicate25 at h25; unfold Predicate31 at h31; unfold flatWronskian.Predicate21 at h121
  linarith only [h0, h2, h4, h5, h6, h9, h11, h12, h14, h15, h17, h18, h24, h25, h31, h121]

private theorem cut6419_55 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate3 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h9 : Predicate9 x) (h10 : Predicate10 x) (h11 : Predicate11 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h17 : Predicate17 x) (h19 : Predicate19 x) (h20 : Predicate20 x) (h31 : Predicate31 x) (h121 : flatWronskian.Predicate21 x) : False := by
  unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate3 at h3; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate9 at h9; unfold Predicate10 at h10; unfold Predicate11 at h11; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate17 at h17; unfold Predicate19 at h19; unfold Predicate20 at h20; unfold Predicate31 at h31; unfold flatWronskian.Predicate21 at h121
  linarith only [h0, h1, h2, h3, h5, h6, h9, h10, h11, h14, h15, h17, h19, h20, h31, h121]

private theorem cut6419_56 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate3 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h8 : Predicate8 x) (h9 : Predicate9 x) (h10 : Predicate10 x) (h11 : Predicate11 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h17 : Predicate17 x) (h19 : Predicate19 x) (h23 : Predicate23 x) (h31 : Predicate31 x) (h121 : flatWronskian.Predicate21 x) : False := by
  unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate3 at h3; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate8 at h8; unfold Predicate9 at h9; unfold Predicate10 at h10; unfold Predicate11 at h11; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate17 at h17; unfold Predicate19 at h19; unfold Predicate23 at h23; unfold Predicate31 at h31; unfold flatWronskian.Predicate21 at h121
  linarith only [h0, h1, h2, h3, h5, h6, h8, h9, h10, h11, h14, h15, h17, h19, h23, h31, h121]

private theorem cut6419_57 (x : ℕ → ℚ) (h0 : Predicate0 x) (h2 : Predicate2 x) (h4 : Predicate4 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h9 : Predicate9 x) (h10 : Predicate10 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h17 : Predicate17 x) (h20 : Predicate20 x) (h25 : Predicate25 x) (h26 : Predicate26 x) (h31 : Predicate31 x) (h121 : flatWronskian.Predicate21 x) : False := by
  unfold Predicate0 at h0; unfold Predicate2 at h2; unfold Predicate4 at h4; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate9 at h9; unfold Predicate10 at h10; unfold Predicate11 at h11; unfold Predicate12 at h12; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate17 at h17; unfold Predicate20 at h20; unfold Predicate25 at h25; unfold Predicate26 at h26; unfold Predicate31 at h31; unfold flatWronskian.Predicate21 at h121
  linarith only [h0, h2, h4, h5, h6, h9, h10, h11, h12, h14, h15, h17, h20, h25, h26, h31, h121]

private theorem cut6419_58 (x : ℕ → ℚ) (h0 : Predicate0 x) (h2 : Predicate2 x) (h4 : Predicate4 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h8 : Predicate8 x) (h9 : Predicate9 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h13 : Predicate13 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h16 : Predicate16 x) (h17 : Predicate17 x) (h21 : Predicate21 x) (h23 : Predicate23 x) (h25 : Predicate25 x) (h26 : Predicate26 x) (h31 : Predicate31 x) (h121 : flatWronskian.Predicate21 x) : False := by
  unfold Predicate0 at h0; unfold Predicate2 at h2; unfold Predicate4 at h4; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate8 at h8; unfold Predicate9 at h9; unfold Predicate11 at h11; unfold Predicate12 at h12; unfold Predicate13 at h13; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate16 at h16; unfold Predicate17 at h17; unfold Predicate21 at h21; unfold Predicate23 at h23; unfold Predicate25 at h25; unfold Predicate26 at h26; unfold Predicate31 at h31; unfold flatWronskian.Predicate21 at h121
  linarith only [h0, h2, h4, h5, h6, h8, h9, h11, h12, h13, h14, h15, h16, h17, h21, h23, h25, h26, h31, h121]

private theorem cut6419_59 (x : ℕ → ℚ) (h0 : Predicate0 x) (h2 : Predicate2 x) (h4 : Predicate4 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h8 : Predicate8 x) (h9 : Predicate9 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h13 : Predicate13 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h16 : Predicate16 x) (h17 : Predicate17 x) (h22 : Predicate22 x) (h23 : Predicate23 x) (h25 : Predicate25 x) (h26 : Predicate26 x) (h31 : Predicate31 x) (h121 : flatWronskian.Predicate21 x) : False := by
  unfold Predicate0 at h0; unfold Predicate2 at h2; unfold Predicate4 at h4; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate8 at h8; unfold Predicate9 at h9; unfold Predicate11 at h11; unfold Predicate12 at h12; unfold Predicate13 at h13; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate16 at h16; unfold Predicate17 at h17; unfold Predicate22 at h22; unfold Predicate23 at h23; unfold Predicate25 at h25; unfold Predicate26 at h26; unfold Predicate31 at h31; unfold flatWronskian.Predicate21 at h121
  linarith only [h0, h2, h4, h5, h6, h8, h9, h11, h12, h13, h14, h15, h16, h17, h22, h23, h25, h26, h31, h121]

private theorem cut6419_60 (x : ℕ → ℚ) (h0 : Predicate0 x) (h2 : Predicate2 x) (h4 : Predicate4 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h9 : Predicate9 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h17 : Predicate17 x) (h24 : Predicate24 x) (h25 : Predicate25 x) (h26 : Predicate26 x) (h31 : Predicate31 x) (h121 : flatWronskian.Predicate21 x) : False := by
  unfold Predicate0 at h0; unfold Predicate2 at h2; unfold Predicate4 at h4; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate9 at h9; unfold Predicate11 at h11; unfold Predicate12 at h12; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate17 at h17; unfold Predicate24 at h24; unfold Predicate25 at h25; unfold Predicate26 at h26; unfold Predicate31 at h31; unfold flatWronskian.Predicate21 at h121
  linarith only [h0, h2, h4, h5, h6, h9, h11, h12, h14, h15, h17, h24, h25, h26, h31, h121]

private theorem cut6419_61 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate3 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h8 : Predicate8 x) (h9 : Predicate9 x) (h10 : Predicate10 x) (h11 : Predicate11 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h17 : Predicate17 x) (h19 : Predicate19 x) (h23 : Predicate23 x) (h27 : Predicate27 x) (h31 : Predicate31 x) : False := by
  unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate3 at h3; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate8 at h8; unfold Predicate9 at h9; unfold Predicate10 at h10; unfold Predicate11 at h11; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate17 at h17; unfold Predicate19 at h19; unfold Predicate23 at h23; unfold Predicate27 at h27; unfold Predicate31 at h31
  linarith only [h0, h1, h2, h3, h5, h6, h8, h9, h10, h11, h14, h15, h17, h19, h23, h27, h31]

private theorem cut6419_62 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate3 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h8 : Predicate8 x) (h9 : Predicate9 x) (h10 : Predicate10 x) (h11 : Predicate11 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h17 : Predicate17 x) (h19 : Predicate19 x) (h23 : Predicate23 x) (h28 : Predicate28 x) (h31 : Predicate31 x) : False := by
  unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate3 at h3; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate8 at h8; unfold Predicate9 at h9; unfold Predicate10 at h10; unfold Predicate11 at h11; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate17 at h17; unfold Predicate19 at h19; unfold Predicate23 at h23; unfold Predicate28 at h28; unfold Predicate31 at h31
  linarith only [h0, h1, h2, h3, h5, h6, h8, h9, h10, h11, h14, h15, h17, h19, h23, h28, h31]

private theorem cut6419_63 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate3 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h9 : Predicate9 x) (h10 : Predicate10 x) (h11 : Predicate11 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h17 : Predicate17 x) (h19 : Predicate19 x) (h24 : Predicate24 x) (h28 : Predicate28 x) (h31 : Predicate31 x) : False := by
  unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate3 at h3; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate9 at h9; unfold Predicate10 at h10; unfold Predicate11 at h11; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate17 at h17; unfold Predicate19 at h19; unfold Predicate24 at h24; unfold Predicate28 at h28; unfold Predicate31 at h31
  linarith only [h0, h1, h2, h3, h5, h6, h9, h10, h11, h14, h15, h17, h19, h24, h28, h31]

private theorem cut6419_64 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate3 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h9 : Predicate9 x) (h10 : Predicate10 x) (h11 : Predicate11 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h17 : Predicate17 x) (h19 : Predicate19 x) (h20 : Predicate20 x) (h29 : Predicate29 x) (h31 : Predicate31 x) : False := by
  unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate3 at h3; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate9 at h9; unfold Predicate10 at h10; unfold Predicate11 at h11; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate17 at h17; unfold Predicate19 at h19; unfold Predicate20 at h20; unfold Predicate29 at h29; unfold Predicate31 at h31
  linarith only [h0, h1, h2, h3, h5, h6, h9, h10, h11, h14, h15, h17, h19, h20, h29, h31]

private theorem cut6419_65 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate3 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h8 : Predicate8 x) (h9 : Predicate9 x) (h10 : Predicate10 x) (h11 : Predicate11 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h17 : Predicate17 x) (h19 : Predicate19 x) (h23 : Predicate23 x) (h29 : Predicate29 x) (h31 : Predicate31 x) : False := by
  unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate3 at h3; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate8 at h8; unfold Predicate9 at h9; unfold Predicate10 at h10; unfold Predicate11 at h11; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate17 at h17; unfold Predicate19 at h19; unfold Predicate23 at h23; unfold Predicate29 at h29; unfold Predicate31 at h31
  linarith only [h0, h1, h2, h3, h5, h6, h8, h9, h10, h11, h14, h15, h17, h19, h23, h29, h31]

private theorem cut6419_66 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate3 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h9 : Predicate9 x) (h10 : Predicate10 x) (h11 : Predicate11 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h17 : Predicate17 x) (h19 : Predicate19 x) (h24 : Predicate24 x) (h29 : Predicate29 x) (h31 : Predicate31 x) : False := by
  unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate3 at h3; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate9 at h9; unfold Predicate10 at h10; unfold Predicate11 at h11; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate17 at h17; unfold Predicate19 at h19; unfold Predicate24 at h24; unfold Predicate29 at h29; unfold Predicate31 at h31
  linarith only [h0, h1, h2, h3, h5, h6, h9, h10, h11, h14, h15, h17, h19, h24, h29, h31]

private theorem cut6419_67 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate3 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h9 : Predicate9 x) (h10 : Predicate10 x) (h11 : Predicate11 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h17 : Predicate17 x) (h19 : Predicate19 x) (h20 : Predicate20 x) (h31 : Predicate31 x) (h122 : flatWronskian.Predicate22 x) : False := by
  unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate3 at h3; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate9 at h9; unfold Predicate10 at h10; unfold Predicate11 at h11; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate17 at h17; unfold Predicate19 at h19; unfold Predicate20 at h20; unfold Predicate31 at h31; unfold flatWronskian.Predicate22 at h122
  linarith only [h0, h1, h2, h3, h5, h6, h9, h10, h11, h14, h15, h17, h19, h20, h31, h122]

private theorem cut6419_68 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h8 : Predicate8 x) (h9 : Predicate9 x) (h10 : Predicate10 x) (h11 : Predicate11 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h17 : Predicate17 x) (h18 : Predicate18 x) (h19 : Predicate19 x) (h23 : Predicate23 x) (h31 : Predicate31 x) (h122 : flatWronskian.Predicate22 x) : False := by
  unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate8 at h8; unfold Predicate9 at h9; unfold Predicate10 at h10; unfold Predicate11 at h11; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate17 at h17; unfold Predicate18 at h18; unfold Predicate19 at h19; unfold Predicate23 at h23; unfold Predicate31 at h31; unfold flatWronskian.Predicate22 at h122
  linarith only [h0, h1, h2, h5, h6, h8, h9, h10, h11, h14, h15, h17, h18, h19, h23, h31, h122]

private theorem cut6419_69 (x : ℕ → ℚ) (h0 : Predicate0 x) (h2 : Predicate2 x) (h4 : Predicate4 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h9 : Predicate9 x) (h10 : Predicate10 x) (h11 : Predicate11 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h17 : Predicate17 x) (h18 : Predicate18 x) (h19 : Predicate19 x) (h24 : Predicate24 x) (h31 : Predicate31 x) (h122 : flatWronskian.Predicate22 x) : False := by
  unfold Predicate0 at h0; unfold Predicate2 at h2; unfold Predicate4 at h4; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate9 at h9; unfold Predicate10 at h10; unfold Predicate11 at h11; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate17 at h17; unfold Predicate18 at h18; unfold Predicate19 at h19; unfold Predicate24 at h24; unfold Predicate31 at h31; unfold flatWronskian.Predicate22 at h122
  linarith only [h0, h2, h4, h5, h6, h9, h10, h11, h14, h15, h17, h18, h19, h24, h31, h122]

private theorem cut6419_70 (x : ℕ → ℚ) (h0 : Predicate0 x) (h2 : Predicate2 x) (h4 : Predicate4 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h9 : Predicate9 x) (h10 : Predicate10 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h17 : Predicate17 x) (h18 : Predicate18 x) (h20 : Predicate20 x) (h25 : Predicate25 x) (h31 : Predicate31 x) (h122 : flatWronskian.Predicate22 x) : False := by
  unfold Predicate0 at h0; unfold Predicate2 at h2; unfold Predicate4 at h4; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate9 at h9; unfold Predicate10 at h10; unfold Predicate11 at h11; unfold Predicate12 at h12; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate17 at h17; unfold Predicate18 at h18; unfold Predicate20 at h20; unfold Predicate25 at h25; unfold Predicate31 at h31; unfold flatWronskian.Predicate22 at h122
  linarith only [h0, h2, h4, h5, h6, h9, h10, h11, h12, h14, h15, h17, h18, h20, h25, h31, h122]

private theorem cut6419_71 (x : ℕ → ℚ) (h0 : Predicate0 x) (h2 : Predicate2 x) (h4 : Predicate4 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h8 : Predicate8 x) (h9 : Predicate9 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h13 : Predicate13 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h16 : Predicate16 x) (h17 : Predicate17 x) (h18 : Predicate18 x) (h21 : Predicate21 x) (h23 : Predicate23 x) (h25 : Predicate25 x) (h31 : Predicate31 x) (h122 : flatWronskian.Predicate22 x) : False := by
  unfold Predicate0 at h0; unfold Predicate2 at h2; unfold Predicate4 at h4; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate8 at h8; unfold Predicate9 at h9; unfold Predicate11 at h11; unfold Predicate12 at h12; unfold Predicate13 at h13; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate16 at h16; unfold Predicate17 at h17; unfold Predicate18 at h18; unfold Predicate21 at h21; unfold Predicate23 at h23; unfold Predicate25 at h25; unfold Predicate31 at h31; unfold flatWronskian.Predicate22 at h122
  linarith only [h0, h2, h4, h5, h6, h8, h9, h11, h12, h13, h14, h15, h16, h17, h18, h21, h23, h25, h31, h122]

private theorem cut6419_72 (x : ℕ → ℚ) (h0 : Predicate0 x) (h2 : Predicate2 x) (h4 : Predicate4 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h8 : Predicate8 x) (h9 : Predicate9 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h13 : Predicate13 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h16 : Predicate16 x) (h17 : Predicate17 x) (h18 : Predicate18 x) (h22 : Predicate22 x) (h23 : Predicate23 x) (h25 : Predicate25 x) (h31 : Predicate31 x) (h122 : flatWronskian.Predicate22 x) : False := by
  unfold Predicate0 at h0; unfold Predicate2 at h2; unfold Predicate4 at h4; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate8 at h8; unfold Predicate9 at h9; unfold Predicate11 at h11; unfold Predicate12 at h12; unfold Predicate13 at h13; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate16 at h16; unfold Predicate17 at h17; unfold Predicate18 at h18; unfold Predicate22 at h22; unfold Predicate23 at h23; unfold Predicate25 at h25; unfold Predicate31 at h31; unfold flatWronskian.Predicate22 at h122
  linarith only [h0, h2, h4, h5, h6, h8, h9, h11, h12, h13, h14, h15, h16, h17, h18, h22, h23, h25, h31, h122]

private theorem cut6419_73 (x : ℕ → ℚ) (h0 : Predicate0 x) (h2 : Predicate2 x) (h4 : Predicate4 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h9 : Predicate9 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h17 : Predicate17 x) (h18 : Predicate18 x) (h24 : Predicate24 x) (h25 : Predicate25 x) (h31 : Predicate31 x) (h122 : flatWronskian.Predicate22 x) : False := by
  unfold Predicate0 at h0; unfold Predicate2 at h2; unfold Predicate4 at h4; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate9 at h9; unfold Predicate11 at h11; unfold Predicate12 at h12; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate17 at h17; unfold Predicate18 at h18; unfold Predicate24 at h24; unfold Predicate25 at h25; unfold Predicate31 at h31; unfold flatWronskian.Predicate22 at h122
  linarith only [h0, h2, h4, h5, h6, h9, h11, h12, h14, h15, h17, h18, h24, h25, h31, h122]

private theorem cut6419_74 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate3 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h8 : Predicate8 x) (h9 : Predicate9 x) (h10 : Predicate10 x) (h11 : Predicate11 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h17 : Predicate17 x) (h19 : Predicate19 x) (h23 : Predicate23 x) (h31 : Predicate31 x) (h122 : flatWronskian.Predicate22 x) : False := by
  unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate3 at h3; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate8 at h8; unfold Predicate9 at h9; unfold Predicate10 at h10; unfold Predicate11 at h11; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate17 at h17; unfold Predicate19 at h19; unfold Predicate23 at h23; unfold Predicate31 at h31; unfold flatWronskian.Predicate22 at h122
  linarith only [h0, h1, h2, h3, h5, h6, h8, h9, h10, h11, h14, h15, h17, h19, h23, h31, h122]

private theorem cut6419_75 (x : ℕ → ℚ) (h0 : Predicate0 x) (h2 : Predicate2 x) (h4 : Predicate4 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h9 : Predicate9 x) (h10 : Predicate10 x) (h11 : Predicate11 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h17 : Predicate17 x) (h19 : Predicate19 x) (h24 : Predicate24 x) (h26 : Predicate26 x) (h31 : Predicate31 x) (h122 : flatWronskian.Predicate22 x) : False := by
  unfold Predicate0 at h0; unfold Predicate2 at h2; unfold Predicate4 at h4; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate9 at h9; unfold Predicate10 at h10; unfold Predicate11 at h11; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate17 at h17; unfold Predicate19 at h19; unfold Predicate24 at h24; unfold Predicate26 at h26; unfold Predicate31 at h31; unfold flatWronskian.Predicate22 at h122
  linarith only [h0, h2, h4, h5, h6, h9, h10, h11, h14, h15, h17, h19, h24, h26, h31, h122]

private theorem cut6419_76 (x : ℕ → ℚ) (h0 : Predicate0 x) (h2 : Predicate2 x) (h4 : Predicate4 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h9 : Predicate9 x) (h10 : Predicate10 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h17 : Predicate17 x) (h20 : Predicate20 x) (h25 : Predicate25 x) (h26 : Predicate26 x) (h31 : Predicate31 x) (h122 : flatWronskian.Predicate22 x) : False := by
  unfold Predicate0 at h0; unfold Predicate2 at h2; unfold Predicate4 at h4; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate9 at h9; unfold Predicate10 at h10; unfold Predicate11 at h11; unfold Predicate12 at h12; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate17 at h17; unfold Predicate20 at h20; unfold Predicate25 at h25; unfold Predicate26 at h26; unfold Predicate31 at h31; unfold flatWronskian.Predicate22 at h122
  linarith only [h0, h2, h4, h5, h6, h9, h10, h11, h12, h14, h15, h17, h20, h25, h26, h31, h122]

private theorem cut6419_77 (x : ℕ → ℚ) (h0 : Predicate0 x) (h2 : Predicate2 x) (h4 : Predicate4 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h8 : Predicate8 x) (h9 : Predicate9 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h13 : Predicate13 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h16 : Predicate16 x) (h17 : Predicate17 x) (h21 : Predicate21 x) (h23 : Predicate23 x) (h25 : Predicate25 x) (h26 : Predicate26 x) (h31 : Predicate31 x) (h122 : flatWronskian.Predicate22 x) : False := by
  unfold Predicate0 at h0; unfold Predicate2 at h2; unfold Predicate4 at h4; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate8 at h8; unfold Predicate9 at h9; unfold Predicate11 at h11; unfold Predicate12 at h12; unfold Predicate13 at h13; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate16 at h16; unfold Predicate17 at h17; unfold Predicate21 at h21; unfold Predicate23 at h23; unfold Predicate25 at h25; unfold Predicate26 at h26; unfold Predicate31 at h31; unfold flatWronskian.Predicate22 at h122
  linarith only [h0, h2, h4, h5, h6, h8, h9, h11, h12, h13, h14, h15, h16, h17, h21, h23, h25, h26, h31, h122]

private theorem cut6419_78 (x : ℕ → ℚ) (h0 : Predicate0 x) (h2 : Predicate2 x) (h4 : Predicate4 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h8 : Predicate8 x) (h9 : Predicate9 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h13 : Predicate13 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h16 : Predicate16 x) (h17 : Predicate17 x) (h22 : Predicate22 x) (h23 : Predicate23 x) (h25 : Predicate25 x) (h26 : Predicate26 x) (h31 : Predicate31 x) (h122 : flatWronskian.Predicate22 x) : False := by
  unfold Predicate0 at h0; unfold Predicate2 at h2; unfold Predicate4 at h4; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate8 at h8; unfold Predicate9 at h9; unfold Predicate11 at h11; unfold Predicate12 at h12; unfold Predicate13 at h13; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate16 at h16; unfold Predicate17 at h17; unfold Predicate22 at h22; unfold Predicate23 at h23; unfold Predicate25 at h25; unfold Predicate26 at h26; unfold Predicate31 at h31; unfold flatWronskian.Predicate22 at h122
  linarith only [h0, h2, h4, h5, h6, h8, h9, h11, h12, h13, h14, h15, h16, h17, h22, h23, h25, h26, h31, h122]

private theorem cut6419_79 (x : ℕ → ℚ) (h0 : Predicate0 x) (h2 : Predicate2 x) (h4 : Predicate4 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h9 : Predicate9 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h17 : Predicate17 x) (h24 : Predicate24 x) (h25 : Predicate25 x) (h26 : Predicate26 x) (h31 : Predicate31 x) (h122 : flatWronskian.Predicate22 x) : False := by
  unfold Predicate0 at h0; unfold Predicate2 at h2; unfold Predicate4 at h4; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate9 at h9; unfold Predicate11 at h11; unfold Predicate12 at h12; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate17 at h17; unfold Predicate24 at h24; unfold Predicate25 at h25; unfold Predicate26 at h26; unfold Predicate31 at h31; unfold flatWronskian.Predicate22 at h122
  linarith only [h0, h2, h4, h5, h6, h9, h11, h12, h14, h15, h17, h24, h25, h26, h31, h122]

private theorem cut6419_80 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate3 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h9 : Predicate9 x) (h10 : Predicate10 x) (h11 : Predicate11 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h17 : Predicate17 x) (h19 : Predicate19 x) (h24 : Predicate24 x) (h31 : Predicate31 x) (h122 : flatWronskian.Predicate22 x) : False := by
  unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate3 at h3; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate9 at h9; unfold Predicate10 at h10; unfold Predicate11 at h11; unfold Predicate14 at h14; unfold Predicate15 at h15; unfold Predicate17 at h17; unfold Predicate19 at h19; unfold Predicate24 at h24; unfold Predicate31 at h31; unfold flatWronskian.Predicate22 at h122
  linarith only [h0, h1, h2, h3, h5, h6, h9, h10, h11, h14, h15, h17, h19, h24, h31, h122]

theorem exclude_rows (x : ℕ → ℚ) (_hx : x 0=1) (source : NativeRows x)
    (rows0 : PriceFailure x) (rows1 : CompanionUpper x) (rows2 : FourthUpper x) (rows3 : FirstPlaneUpper x)
    (rows4 : PolarUpper x) (hdy : Predicate34 x) (hdz : Predicate35 x) (hpole : Predicate36 x) (haux : Predicate37 x)
    (htot : flatWronskian.PriceFailure x) : False := by
  rcases htot with ht | ht | ht | ht | ht | ht
  · exact cut6419_0 x source.row2 source.row4 source.row6 source.row7 haux ht
  · exact cut6419_1 x source.row2 source.row4 source.row5 source.row6 source.row7 haux ht
  · rcases rows0 with hp | hp | hp | hp | hp | hp
    · rcases rows1 with hc | hc
      · rcases rows2 with hf | hf | hf
        · exact cut6419_2 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf source.row31 ht
        · exact cut6419_3 x source.row0 source.row2 source.row4 source.row5 source.row6 source.row8 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hp hc hf source.row31 ht
        · exact cut6419_4 x source.row0 source.row2 source.row4 source.row5 source.row6 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hp hc hf source.row31 ht
      · rcases rows2 with hf | hf | hf
        · exact cut6419_5 x source.row0 source.row2 source.row4 source.row5 source.row6 source.row9 source.row10 source.row11 source.row12 source.row14 source.row15 source.row17 hp hf hc source.row31 ht
        · rcases rows3 with ha | ha
          · exact cut6419_6 x source.row0 source.row2 source.row4 source.row5 source.row6 source.row8 source.row9 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 hp ha hf hc source.row31 ht
          · exact cut6419_7 x source.row0 source.row2 source.row4 source.row5 source.row6 source.row8 source.row9 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 hp ha hf hc source.row31 ht
        · exact cut6419_8 x source.row0 source.row2 source.row4 source.row5 source.row6 source.row9 source.row11 source.row12 source.row14 source.row15 source.row17 hp hf hc source.row31 ht
    · rcases rows1 with hc | hc
      · rcases rows2 with hf | hf | hf
        · exact cut6419_9 x source.row0 source.row1 source.row2 source.row5 source.row6 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf hp source.row31 ht
        · exact cut6419_10 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf source.row31 ht
        · exact cut6419_11 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf source.row31 ht
      · rcases rows2 with hf | hf | hf
        · exact cut6419_12 x source.row0 source.row1 source.row2 source.row5 source.row6 source.row9 source.row10 source.row11 source.row12 source.row14 source.row15 source.row17 hf hc hp source.row31 ht
        · rcases rows3 with ha | ha
          · exact cut6419_13 x source.row0 source.row2 source.row4 source.row5 source.row6 source.row8 source.row9 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 ha hf hc hp source.row31 ht
          · exact cut6419_14 x source.row0 source.row2 source.row4 source.row5 source.row6 source.row8 source.row9 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 ha hf hc hp source.row31 ht
        · exact cut6419_15 x source.row0 source.row2 source.row4 source.row5 source.row6 source.row9 source.row11 source.row12 source.row14 source.row15 source.row17 hf hc hp source.row31 ht
    · rcases rows1 with hc | hc
      · rcases rows2 with hf | hf | hf
        · exact cut6419_2 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf source.row31 ht
        · exact cut6419_10 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf source.row31 ht
        · exact cut6419_11 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf source.row31 ht
      · rcases rows2 with hf | hf | hf
        · exact cut6419_16 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row10 source.row11 source.row12 source.row14 source.row15 source.row17 hf hc hp source.row31
        · rcases rows3 with ha | ha
          · exact cut6419_17 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 ha hf hc hp source.row31
          · exact cut6419_18 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 ha hf hc hp source.row31
        · exact cut6419_19 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row11 source.row12 source.row14 source.row15 source.row17 hf hc hp source.row31
    · rcases rows1 with hc | hc
      · rcases rows2 with hf | hf | hf
        · exact cut6419_20 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf hp source.row31
        · exact cut6419_10 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf source.row31 ht
        · exact cut6419_11 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf source.row31 ht
      · rcases rows2 with hf | hf | hf
        · exact cut6419_21 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row10 source.row11 source.row12 source.row14 source.row15 source.row17 hf hc hp source.row31
        · rcases rows3 with ha | ha
          · exact cut6419_22 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 ha hf hc hp source.row31
          · exact cut6419_23 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 ha hf hc hp source.row31
        · exact cut6419_24 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row11 source.row12 source.row14 source.row15 source.row17 hf hc hp source.row31
    · rcases rows1 with hc | hc
      · rcases rows2 with hf | hf | hf
        · exact cut6419_2 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf source.row31 ht
        · exact cut6419_10 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf source.row31 ht
        · exact cut6419_11 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf source.row31 ht
      · rcases rows2 with hf | hf | hf
        · exact cut6419_25 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row10 source.row11 source.row12 source.row14 source.row15 source.row17 hf hc hp source.row31
        · rcases rows3 with ha | ha
          · exact cut6419_26 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 ha hf hc hp source.row31
          · exact cut6419_27 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 ha hf hc hp source.row31
        · exact cut6419_28 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row11 source.row12 source.row14 source.row15 source.row17 hf hc hp source.row31
    · rcases rows1 with hc | hc
      · rcases rows2 with hf | hf | hf
        · exact cut6419_29 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf hp source.row31
        · exact cut6419_30 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf hp source.row31
        · exact cut6419_31 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf hp source.row31
      · rcases rows2 with hf | hf | hf
        · exact cut6419_32 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row10 source.row11 source.row12 source.row14 source.row15 source.row17 hf hc hp source.row31
        · rcases rows3 with ha | ha
          · exact cut6419_33 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 ha hf hc hp source.row31
          · exact cut6419_34 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 ha hf hc hp source.row31
        · exact cut6419_35 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row11 source.row12 source.row14 source.row15 source.row17 hf hc hp source.row31
  · rcases rows0 with hp | hp | hp | hp | hp | hp
    · rcases rows1 with hc | hc
      · rcases rows2 with hf | hf | hf
        · exact cut6419_36 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf source.row31 ht
        · exact cut6419_37 x source.row0 source.row1 source.row2 source.row5 source.row6 source.row8 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hp hc hf source.row31 ht
        · exact cut6419_38 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf source.row31 ht
      · rcases rows2 with hf | hf | hf
        · exact cut6419_39 x source.row0 source.row1 source.row2 source.row5 source.row6 source.row9 source.row10 source.row11 source.row12 source.row14 source.row15 source.row17 hp hf hc source.row31 ht
        · rcases rows3 with ha | ha
          · exact cut6419_40 x source.row0 source.row2 source.row4 source.row5 source.row6 source.row10 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 hp ha hf hc ht
          · exact cut6419_41 x source.row0 source.row2 source.row4 source.row5 source.row6 source.row8 source.row9 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 hp ha hf hc source.row31 ht
        · exact cut6419_42 x source.row0 source.row2 source.row4 source.row5 source.row6 source.row9 source.row11 source.row12 source.row14 source.row15 source.row17 hp hf hc source.row31 ht
    · rcases rows1 with hc | hc
      · rcases rows2 with hf | hf | hf
        · exact cut6419_36 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf source.row31 ht
        · exact cut6419_43 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf source.row31 ht
        · exact cut6419_38 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf source.row31 ht
      · rcases rows2 with hf | hf | hf
        · exact cut6419_44 x source.row0 source.row1 source.row2 source.row5 source.row6 source.row9 source.row10 source.row11 source.row12 source.row14 source.row15 source.row17 hf hc hp source.row31 ht
        · rcases rows3 with ha | ha
          · exact cut6419_45 x source.row0 source.row2 source.row4 source.row5 source.row6 source.row8 source.row9 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 ha hf hc hp source.row31 ht
          · exact cut6419_46 x source.row0 source.row2 source.row4 source.row5 source.row6 source.row8 source.row9 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 ha hf hc hp source.row31 ht
        · exact cut6419_47 x source.row0 source.row2 source.row4 source.row5 source.row6 source.row9 source.row11 source.row12 source.row14 source.row15 source.row17 hf hc hp source.row31 ht
    · rcases rows1 with hc | hc
      · rcases rows2 with hf | hf | hf
        · exact cut6419_36 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf source.row31 ht
        · exact cut6419_43 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf source.row31 ht
        · exact cut6419_38 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf source.row31 ht
      · rcases rows2 with hf | hf | hf
        · exact cut6419_16 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row10 source.row11 source.row12 source.row14 source.row15 source.row17 hf hc hp source.row31
        · rcases rows3 with ha | ha
          · exact cut6419_17 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 ha hf hc hp source.row31
          · exact cut6419_18 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 ha hf hc hp source.row31
        · exact cut6419_19 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row11 source.row12 source.row14 source.row15 source.row17 hf hc hp source.row31
    · rcases rows1 with hc | hc
      · rcases rows2 with hf | hf | hf
        · exact cut6419_20 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf hp source.row31
        · exact cut6419_43 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf source.row31 ht
        · exact cut6419_38 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf source.row31 ht
      · rcases rows2 with hf | hf | hf
        · exact cut6419_21 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row10 source.row11 source.row12 source.row14 source.row15 source.row17 hf hc hp source.row31
        · rcases rows3 with ha | ha
          · exact cut6419_22 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 ha hf hc hp source.row31
          · exact cut6419_23 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 ha hf hc hp source.row31
        · exact cut6419_24 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row11 source.row12 source.row14 source.row15 source.row17 hf hc hp source.row31
    · rcases rows1 with hc | hc
      · rcases rows2 with hf | hf | hf
        · exact cut6419_36 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf source.row31 ht
        · exact cut6419_43 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf source.row31 ht
        · exact cut6419_38 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf source.row31 ht
      · rcases rows2 with hf | hf | hf
        · exact cut6419_25 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row10 source.row11 source.row12 source.row14 source.row15 source.row17 hf hc hp source.row31
        · rcases rows3 with ha | ha
          · exact cut6419_26 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 ha hf hc hp source.row31
          · exact cut6419_27 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 ha hf hc hp source.row31
        · exact cut6419_28 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row11 source.row12 source.row14 source.row15 source.row17 hf hc hp source.row31
    · rcases rows1 with hc | hc
      · rcases rows2 with hf | hf | hf
        · exact cut6419_29 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf hp source.row31
        · exact cut6419_30 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf hp source.row31
        · exact cut6419_31 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf hp source.row31
      · rcases rows2 with hf | hf | hf
        · exact cut6419_32 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row10 source.row11 source.row12 source.row14 source.row15 source.row17 hf hc hp source.row31
        · rcases rows3 with ha | ha
          · exact cut6419_33 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 ha hf hc hp source.row31
          · exact cut6419_34 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 ha hf hc hp source.row31
        · exact cut6419_35 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row11 source.row12 source.row14 source.row15 source.row17 hf hc hp source.row31
  · rcases rows0 with hp | hp | hp | hp | hp | hp
    · rcases rows1 with hc | hc
      · rcases rows2 with hf | hf | hf
        · exact cut6419_48 x source.row0 source.row2 source.row4 source.row5 source.row6 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hp hc hf source.row31 ht
        · exact cut6419_49 x source.row0 source.row1 source.row2 source.row5 source.row6 source.row8 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hp hc hf source.row31 ht
        · exact cut6419_50 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf source.row31 ht
      · rcases rows2 with hf | hf | hf
        · exact cut6419_51 x source.row0 source.row1 source.row2 source.row5 source.row6 source.row9 source.row10 source.row11 source.row12 source.row14 source.row15 source.row17 hp hf hc source.row31 ht
        · rcases rows3 with ha | ha
          · exact cut6419_52 x source.row0 source.row2 source.row4 source.row5 source.row6 source.row8 source.row9 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 hp ha hf hc source.row31 ht
          · exact cut6419_53 x source.row0 source.row2 source.row4 source.row5 source.row6 source.row8 source.row9 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 hp ha hf hc source.row31 ht
        · exact cut6419_54 x source.row0 source.row2 source.row4 source.row5 source.row6 source.row9 source.row11 source.row12 source.row14 source.row15 source.row17 hp hf hc source.row31 ht
    · rcases rows1 with hc | hc
      · rcases rows2 with hf | hf | hf
        · exact cut6419_55 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf source.row31 ht
        · exact cut6419_56 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf source.row31 ht
        · exact cut6419_50 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf source.row31 ht
      · rcases rows2 with hf | hf | hf
        · exact cut6419_57 x source.row0 source.row2 source.row4 source.row5 source.row6 source.row9 source.row10 source.row11 source.row12 source.row14 source.row15 source.row17 hf hc hp source.row31 ht
        · rcases rows3 with ha | ha
          · exact cut6419_58 x source.row0 source.row2 source.row4 source.row5 source.row6 source.row8 source.row9 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 ha hf hc hp source.row31 ht
          · exact cut6419_59 x source.row0 source.row2 source.row4 source.row5 source.row6 source.row8 source.row9 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 ha hf hc hp source.row31 ht
        · exact cut6419_60 x source.row0 source.row2 source.row4 source.row5 source.row6 source.row9 source.row11 source.row12 source.row14 source.row15 source.row17 hf hc hp source.row31 ht
    · rcases rows1 with hc | hc
      · rcases rows2 with hf | hf | hf
        · exact cut6419_55 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf source.row31 ht
        · exact cut6419_61 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf hp source.row31
        · exact cut6419_50 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf source.row31 ht
      · rcases rows2 with hf | hf | hf
        · exact cut6419_16 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row10 source.row11 source.row12 source.row14 source.row15 source.row17 hf hc hp source.row31
        · rcases rows3 with ha | ha
          · exact cut6419_17 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 ha hf hc hp source.row31
          · exact cut6419_18 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 ha hf hc hp source.row31
        · exact cut6419_19 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row11 source.row12 source.row14 source.row15 source.row17 hf hc hp source.row31
    · rcases rows1 with hc | hc
      · rcases rows2 with hf | hf | hf
        · exact cut6419_20 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf hp source.row31
        · exact cut6419_62 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf hp source.row31
        · exact cut6419_63 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf hp source.row31
      · rcases rows2 with hf | hf | hf
        · exact cut6419_21 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row10 source.row11 source.row12 source.row14 source.row15 source.row17 hf hc hp source.row31
        · rcases rows3 with ha | ha
          · exact cut6419_22 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 ha hf hc hp source.row31
          · exact cut6419_23 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 ha hf hc hp source.row31
        · exact cut6419_24 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row11 source.row12 source.row14 source.row15 source.row17 hf hc hp source.row31
    · rcases rows1 with hc | hc
      · rcases rows2 with hf | hf | hf
        · exact cut6419_64 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf hp source.row31
        · exact cut6419_65 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf hp source.row31
        · exact cut6419_66 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf hp source.row31
      · rcases rows2 with hf | hf | hf
        · exact cut6419_25 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row10 source.row11 source.row12 source.row14 source.row15 source.row17 hf hc hp source.row31
        · rcases rows3 with ha | ha
          · exact cut6419_26 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 ha hf hc hp source.row31
          · exact cut6419_27 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 ha hf hc hp source.row31
        · exact cut6419_28 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row11 source.row12 source.row14 source.row15 source.row17 hf hc hp source.row31
    · rcases rows1 with hc | hc
      · rcases rows2 with hf | hf | hf
        · exact cut6419_29 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf hp source.row31
        · exact cut6419_30 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf hp source.row31
        · exact cut6419_31 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf hp source.row31
      · rcases rows2 with hf | hf | hf
        · exact cut6419_32 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row10 source.row11 source.row12 source.row14 source.row15 source.row17 hf hc hp source.row31
        · rcases rows3 with ha | ha
          · exact cut6419_33 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 ha hf hc hp source.row31
          · exact cut6419_34 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 ha hf hc hp source.row31
        · exact cut6419_35 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row11 source.row12 source.row14 source.row15 source.row17 hf hc hp source.row31
  · rcases rows0 with hp | hp | hp | hp | hp | hp
    · rcases rows1 with hc | hc
      · rcases rows2 with hf | hf | hf
        · exact cut6419_67 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf source.row31 ht
        · exact cut6419_68 x source.row0 source.row1 source.row2 source.row5 source.row6 source.row8 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hp hc hf source.row31 ht
        · exact cut6419_69 x source.row0 source.row2 source.row4 source.row5 source.row6 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hp hc hf source.row31 ht
      · rcases rows2 with hf | hf | hf
        · exact cut6419_70 x source.row0 source.row2 source.row4 source.row5 source.row6 source.row9 source.row10 source.row11 source.row12 source.row14 source.row15 source.row17 hp hf hc source.row31 ht
        · rcases rows3 with ha | ha
          · exact cut6419_71 x source.row0 source.row2 source.row4 source.row5 source.row6 source.row8 source.row9 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 hp ha hf hc source.row31 ht
          · exact cut6419_72 x source.row0 source.row2 source.row4 source.row5 source.row6 source.row8 source.row9 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 hp ha hf hc source.row31 ht
        · exact cut6419_73 x source.row0 source.row2 source.row4 source.row5 source.row6 source.row9 source.row11 source.row12 source.row14 source.row15 source.row17 hp hf hc source.row31 ht
    · rcases rows1 with hc | hc
      · rcases rows2 with hf | hf | hf
        · exact cut6419_67 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf source.row31 ht
        · exact cut6419_74 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf source.row31 ht
        · exact cut6419_75 x source.row0 source.row2 source.row4 source.row5 source.row6 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf hp source.row31 ht
      · rcases rows2 with hf | hf | hf
        · exact cut6419_76 x source.row0 source.row2 source.row4 source.row5 source.row6 source.row9 source.row10 source.row11 source.row12 source.row14 source.row15 source.row17 hf hc hp source.row31 ht
        · rcases rows3 with ha | ha
          · exact cut6419_77 x source.row0 source.row2 source.row4 source.row5 source.row6 source.row8 source.row9 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 ha hf hc hp source.row31 ht
          · exact cut6419_78 x source.row0 source.row2 source.row4 source.row5 source.row6 source.row8 source.row9 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 ha hf hc hp source.row31 ht
        · exact cut6419_79 x source.row0 source.row2 source.row4 source.row5 source.row6 source.row9 source.row11 source.row12 source.row14 source.row15 source.row17 hf hc hp source.row31 ht
    · rcases rows1 with hc | hc
      · rcases rows2 with hf | hf | hf
        · exact cut6419_67 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf source.row31 ht
        · exact cut6419_74 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf source.row31 ht
        · exact cut6419_80 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf source.row31 ht
      · rcases rows2 with hf | hf | hf
        · exact cut6419_16 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row10 source.row11 source.row12 source.row14 source.row15 source.row17 hf hc hp source.row31
        · rcases rows3 with ha | ha
          · exact cut6419_17 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 ha hf hc hp source.row31
          · exact cut6419_18 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 ha hf hc hp source.row31
        · exact cut6419_19 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row11 source.row12 source.row14 source.row15 source.row17 hf hc hp source.row31
    · rcases rows1 with hc | hc
      · rcases rows2 with hf | hf | hf
        · exact cut6419_20 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf hp source.row31
        · exact cut6419_62 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf hp source.row31
        · exact cut6419_63 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf hp source.row31
      · rcases rows2 with hf | hf | hf
        · exact cut6419_21 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row10 source.row11 source.row12 source.row14 source.row15 source.row17 hf hc hp source.row31
        · rcases rows3 with ha | ha
          · exact cut6419_22 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 ha hf hc hp source.row31
          · exact cut6419_23 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 ha hf hc hp source.row31
        · exact cut6419_24 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row11 source.row12 source.row14 source.row15 source.row17 hf hc hp source.row31
    · rcases rows1 with hc | hc
      · rcases rows2 with hf | hf | hf
        · exact cut6419_64 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf hp source.row31
        · exact cut6419_65 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf hp source.row31
        · exact cut6419_66 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf hp source.row31
      · rcases rows2 with hf | hf | hf
        · exact cut6419_25 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row10 source.row11 source.row12 source.row14 source.row15 source.row17 hf hc hp source.row31
        · rcases rows3 with ha | ha
          · exact cut6419_26 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 ha hf hc hp source.row31
          · exact cut6419_27 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 ha hf hc hp source.row31
        · exact cut6419_28 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row11 source.row12 source.row14 source.row15 source.row17 hf hc hp source.row31
    · rcases rows1 with hc | hc
      · rcases rows2 with hf | hf | hf
        · exact cut6419_29 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf hp source.row31
        · exact cut6419_30 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf hp source.row31
        · exact cut6419_31 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row10 source.row11 source.row14 source.row15 source.row17 hc hf hp source.row31
      · rcases rows2 with hf | hf | hf
        · exact cut6419_32 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row10 source.row11 source.row12 source.row14 source.row15 source.row17 hf hc hp source.row31
        · rcases rows3 with ha | ha
          · exact cut6419_33 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 ha hf hc hp source.row31
          · exact cut6419_34 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 ha hf hc hp source.row31
        · exact cut6419_35 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row9 source.row11 source.row12 source.row14 source.row15 source.row17 hf hc hp source.row31
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.alphaNonzeroCross6412
