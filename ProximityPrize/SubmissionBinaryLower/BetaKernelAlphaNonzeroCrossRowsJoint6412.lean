import ProximityPrize.SubmissionBinaryLower.H16TotalNativeFailure6407
import ProximityPrize.SubmissionBinaryLower.H16JointFailure6412
import ProximityPrize.SubmissionBinaryLower.BetaKernel_j0_0_0
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 2800000
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.alphaNonzeroCrossJoint6412
def Predicate0 (x : ℕ → ℚ) : Prop := ((x 4) ≥ (0 : ℚ))
def Predicate1 (x : ℕ → ℚ) : Prop := ((x 5) ≥ (0 : ℚ))
def Predicate2 (x : ℕ → ℚ) : Prop := ((x 6) ≥ (0 : ℚ))
def Predicate3 (x : ℕ → ℚ) : Prop := ((x 7) ≥ (0 : ℚ))
def Predicate4 (x : ℕ → ℚ) : Prop := (((x 7) + ((3 : ℚ) * (x 6))) ≤ (63426 : ℚ))
def Predicate5 (x : ℕ → ℚ) : Prop := ((x 2) = ((x 1) + (5242874 : ℚ)))
def Predicate6 (x : ℕ → ℚ) : Prop := ((x 3) = ((x 4) + (x 5)))
def Predicate7 (x : ℕ → ℚ) : Prop := (((x 1) + ((2 : ℚ) * (x 3))) < (416044 : ℚ))
def Predicate8 (x : ℕ → ℚ) : Prop := ((x 8) ≤ (x 1))
def Predicate9 (x : ℕ → ℚ) : Prop := (((x 9) + (2 : ℚ)) ≤ (x 1))
def Predicate10 (x : ℕ → ℚ) : Prop := ((x 12) ≥ (0 : ℚ))
def Predicate11 (x : ℕ → ℚ) : Prop := (((x 10) + (x 12) + (5 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
def Predicate12 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 13)) + (x 12) + (3 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
def Predicate13 (x : ℕ → ℚ) : Prop := ((x 13) = ((x 15) + ((2 : ℚ) * (x 16))))
def Predicate14 (x : ℕ → ℚ) : Prop := (((524288 : ℚ) - (x 21) - (x 17)) ≤ (x 22))
def Predicate15 (x : ℕ → ℚ) : Prop := ((((4 : ℚ) * (x 17)) + ((2 : ℚ) * (x 18))) ≤ (x 15))
def Predicate16 (x : ℕ → ℚ) : Prop := (((x 14) + (x 10) + ((3 : ℚ) * (x 3))) ≥ (524288 : ℚ))
def Predicate17 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (((1048576 : ℚ) + (x 13)) - (x 11))) + ((2 : ℚ) * (x 22))) ≤ (((4 : ℚ) * (x 10)) + (x 19) + (x 18) + ((14 : ℚ) * (x 3)) + ((-16 : ℚ) * (x 6))))
def Predicate18 (x : ℕ → ℚ) : Prop := ((((((115669367 : ℚ) + ((-(472 : ℚ)) * (x 4))) + ((-(472 : ℚ)) * (x 5))) + ((8728 : ℚ) * (x 6))) + ((-(472 : ℚ)) * (x 7))) < (0 : ℚ))
def Predicate19 (x : ℕ → ℚ) : Prop := ((x 11) ≤ ((x 13) + (x 1) + (-4 : ℚ)))
def Predicate20 (x : ℕ → ℚ) : Prop := (((4 : ℚ) * (x 21)) ≤ ((x 1) - (x 8) - (4 : ℚ)))
def Predicate21 (x : ℕ → ℚ) : Prop := (((x 19) + (x 14)) ≤ ((x 16) + ((x 1) / (2 : ℚ)) + (-2 : ℚ)))
def Predicate22 (x : ℕ → ℚ) : Prop := (((x 19) + (x 14)) ≤ ((x 16) + ((((x 9) + (x 1)) - (x 13)) / (2 : ℚ)) + (-((x 12) / (4 : ℚ))) + (-((7 : ℚ) / (4 : ℚ)))))
def Predicate23 (x : ℕ → ℚ) : Prop := (((4 : ℚ) * (x 21)) ≤ (((4 : ℚ) * (x 12)) - (4 : ℚ)))
def Predicate24 (x : ℕ → ℚ) : Prop := (((4 : ℚ) * (x 21)) ≤ ((x 9) + (-(x 8)) + ((2 : ℚ) * (x 12)) + (-2 : ℚ)))
def Predicate25 (x : ℕ → ℚ) : Prop := ((x 11) ≤ (((2 : ℚ) * (x 13)) + ((2 : ℚ) * (x 12)) + (-2 : ℚ)))
def Predicate26 (x : ℕ → ℚ) : Prop := (((((((120912242 : ℚ) + ((-(1 : ℚ)) * (x 2))) + ((-(472 : ℚ)) * (x 4))) + ((-(472 : ℚ)) * (x 5))) + ((8728 : ℚ) * (x 6))) + ((-(472 : ℚ)) * (x 7))) < (0 : ℚ))
def Predicate27 (x : ℕ → ℚ) : Prop := (((((((-(575316889444717140207996 : ℚ)) + ((104209897672936854 : ℚ) * (x 2))) + ((283387958973629156 : ℚ) * (x 4))) + ((141688619487695484 : ℚ) * (x 5))) + ((-(107037468987312608 : ℚ)) * (x 6))) + ((337035478660 : ℚ) * (x 7))) ≤ (0 : ℚ))
def Predicate28 (x : ℕ → ℚ) : Prop := (((((((-(575311582672894474454646 : ℚ)) + ((104209885627677258 : ℚ) * (x 2))) + ((283388403815013902 : ℚ) * (x 4))) + ((141689080707502022 : ℚ) * (x 5))) + ((-(107015006480155648 : ℚ)) * (x 6))) + ((814632428936 : ℚ) * (x 7))) ≤ (0 : ℚ))
def Predicate29 (x : ℕ → ℚ) : Prop := (((((((-(1150633778231036573612214 : ℚ)) + ((208419795226613712 : ℚ) * (x 2))) + ((566775917622945782 : ℚ) * (x 4))) + ((283377238813241030 : ℚ) * (x 5))) + ((-(214074937852130732 : ℚ)) * (x 6))) + ((674070957320 : ℚ) * (x 7))) ≤ (0 : ℚ))
def Predicate30 (x : ℕ → ℚ) : Prop := (((((((-(1150623164687391242105514 : ℚ)) + ((208419771136094520 : ℚ) * (x 2))) + ((566776807305715274 : ℚ) * (x 4))) + ((283378161252854106 : ℚ) * (x 5))) + ((-(214030012837816812 : ℚ)) * (x 6))) + ((1629264857872 : ℚ) * (x 7))) ≤ (0 : ℚ))
def Predicate31 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 19)) + (x 15) + (1 : ℚ)) ≤ ((x 8) + (x 9)))
def Predicate32 (x : ℕ → ℚ) : Prop := ((x 11) ≤ (x 10))
def Predicate33 (x : ℕ → ℚ) : Prop := ((x 11) ≤ (((2 : ℚ) * (x 8)) + ((4 : ℚ) * (x 14))))
def Predicate34 (x : ℕ → ℚ) : Prop := ((0 : ℚ) ≤ (x 16))
def Predicate35 (x : ℕ → ℚ) : Prop := ((0 : ℚ) ≤ (x 17))
def Predicate36 (x : ℕ → ℚ) : Prop := ((0 : ℚ) ≤ (x 22))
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
def Total0 (x : ℕ→ℚ) : Prop := ((((((207561319 : ℚ) + ((-(160 : ℚ)) * (x 4))) + ((-(160 : ℚ)) * (x 5))) + ((1940 : ℚ) * (x 6))) + ((-(160 : ℚ)) * (x 7))) < (0 : ℚ))
def Total1 (x : ℕ→ℚ) : Prop := (((((((212804194 : ℚ) + ((-(1 : ℚ)) * (x 2))) + ((-(160 : ℚ)) * (x 4))) + ((-(160 : ℚ)) * (x 5))) + ((1940 : ℚ) * (x 6))) + ((-(160 : ℚ)) * (x 7))) < (0 : ℚ))
def Total2 (x : ℕ→ℚ) : Prop := (((((((-(23919082555248037801652 : ℚ)) + ((4330922814895838 : ℚ) * (x 2))) + ((11926129281111996 : ℚ) * (x 4))) + ((5962028001004356 : ℚ) * (x 5))) + ((-(3794857713416986 : ℚ)) * (x 6))) + ((4708424560 : ℚ) * (x 7))) ≤ (0 : ℚ))
def Total3 (x : ℕ→ℚ) : Prop := (((((((-(23919050319428242725738 : ℚ)) + ((4330922377470696 : ℚ) * (x 2))) + ((11926132470788754 : ℚ) * (x 4))) + ((5962031793057234 : ℚ) * (x 5))) + ((-(3794681763687052 : ℚ)) * (x 6))) + ((9102643680 : ℚ) * (x 7))) ≤ (0 : ℚ))
def Total4 (x : ℕ→ℚ) : Prop := (((((((-(47838165086576949367270 : ℚ)) + ((8661845625460734 : ℚ) * (x 2))) + ((23852258550297830 : ℚ) * (x 4))) + ((11924055996046670 : ℚ) * (x 5))) + ((-(7589715423039108 : ℚ)) * (x 6))) + ((9416849120 : ℚ) * (x 7))) ≤ (0 : ℚ))
def Total5 (x : ℕ→ℚ) : Prop := (((((((-(47838100614937359215442 : ℚ)) + ((8661844750610450 : ℚ) * (x 2))) + ((23852264929651346 : ℚ) * (x 4))) + ((11924063580152426 : ℚ) * (x 5))) + ((-(7589363523579240 : ℚ)) * (x 6))) + ((18205287360 : ℚ) * (x 7))) ≤ (0 : ℚ))
def TotalFailure (x : ℕ→ℚ) : Prop := Total0 x ∨ Total1 x ∨ Total2 x ∨ Total3 x ∨ Total4 x ∨ Total5 x
private theorem rat_nonneg_t {a : ℤ} (h : (0:ℚ)≤a) : 0≤a := by exact_mod_cast h
private theorem rat_pos_t {a : ℤ} (h : (0:ℚ)<a) : 0<a := by exact_mod_cast h

theorem total_failure6416 {x : ℕ→ℚ} {wf n₀ n₁ n₃ exc : ℤ}
    (w : x 2=wf) (a : x 4=n₀) (b : x 5=n₁) (c : x 6=n₃) (e : x 7=exc)
    (unpaid : ¬B6407H16Total.EncodedPass wf n₀ n₁ n₃ exc) : TotalFailure x := by
  by_contra h
  apply unpaid
  unfold TotalFailure at h
  push_neg at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  unfold Total0 at h₁
  unfold Total1 at h₂
  unfold Total2 at h₃
  unfold Total3 at h₄
  unfold Total4 at h₅
  unfold Total5 at h₆
  rw [a,b,c,e] at h₁
  rw [w,a,b,c,e] at h₂ h₃ h₄ h₅ h₆
  refine ⟨?_,?_,?_⟩
  · apply rat_nonneg_t
    push_cast
    linarith only [le_of_not_gt h₁]
  · apply rat_nonneg_t
    push_cast
    linarith only [le_of_not_gt h₂]
  · intro q hq u
    apply rat_pos_t
    rcases hq with rfl|rfl <;> cases u <;>
      norm_num [B6407H16Total.encodedMargin] <;> push_cast
    · linarith only [lt_of_not_ge h₃]
    · linarith only [lt_of_not_ge h₄]
    · linarith only [lt_of_not_ge h₅]
    · linarith only [lt_of_not_ge h₆]





private theorem r3cut0 (x : ℕ→ℚ) (h0 : Predicate10 x) (h1 : Predicate11 x) (h2 : Predicate14 x) (h3 : Predicate15 x) (h4 : Predicate17 x) (h5 : Predicate18 x) (h6 : Predicate19 x) (h7 : Predicate2 x) (h8 : Predicate20 x) (h9 : Predicate31 x) (h10 : Predicate4 x) (h11 : Predicate6 x) (h12 : Predicate7 x) (h13 : Predicate9 x) : False := by
  unfold Predicate10 at h0
  unfold Predicate11 at h1
  unfold Predicate14 at h2
  unfold Predicate15 at h3
  unfold Predicate17 at h4
  unfold Predicate18 at h5
  unfold Predicate19 at h6
  unfold Predicate2 at h7
  unfold Predicate20 at h8
  unfold Predicate31 at h9
  unfold Predicate4 at h10
  unfold Predicate6 at h11
  unfold Predicate7 at h12
  unfold Predicate9 at h13
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
private theorem r3cut1 (x : ℕ→ℚ) (h0 : Predicate10 x) (h1 : Predicate11 x) (h2 : Predicate14 x) (h3 : Predicate15 x) (h4 : Predicate17 x) (h5 : Predicate18 x) (h6 : Predicate19 x) (h7 : Predicate2 x) (h8 : Predicate23 x) (h9 : Predicate31 x) (h10 : Predicate4 x) (h11 : Predicate6 x) (h12 : Predicate7 x) (h13 : Predicate8 x) (h14 : Predicate9 x) : False := by
  unfold Predicate10 at h0
  unfold Predicate11 at h1
  unfold Predicate14 at h2
  unfold Predicate15 at h3
  unfold Predicate17 at h4
  unfold Predicate18 at h5
  unfold Predicate19 at h6
  unfold Predicate2 at h7
  unfold Predicate23 at h8
  unfold Predicate31 at h9
  unfold Predicate4 at h10
  unfold Predicate6 at h11
  unfold Predicate7 at h12
  unfold Predicate8 at h13
  unfold Predicate9 at h14
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
private theorem r3cut2 (x : ℕ→ℚ) (h0 : Predicate10 x) (h1 : Predicate11 x) (h2 : Predicate14 x) (h3 : Predicate15 x) (h4 : Predicate17 x) (h5 : Predicate18 x) (h6 : Predicate19 x) (h7 : Predicate2 x) (h8 : Predicate24 x) (h9 : Predicate31 x) (h10 : Predicate4 x) (h11 : Predicate6 x) (h12 : Predicate7 x) (h13 : Predicate9 x) : False := by
  unfold Predicate10 at h0
  unfold Predicate11 at h1
  unfold Predicate14 at h2
  unfold Predicate15 at h3
  unfold Predicate17 at h4
  unfold Predicate18 at h5
  unfold Predicate19 at h6
  unfold Predicate2 at h7
  unfold Predicate24 at h8
  unfold Predicate31 at h9
  unfold Predicate4 at h10
  unfold Predicate6 at h11
  unfold Predicate7 at h12
  unfold Predicate9 at h13
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
private theorem r3cut3 (x : ℕ→ℚ) (h0 : Predicate10 x) (h1 : Predicate11 x) (h2 : Predicate12 x) (h3 : Predicate14 x) (h4 : Predicate15 x) (h5 : Predicate17 x) (h6 : Predicate18 x) (h7 : Predicate2 x) (h8 : Predicate20 x) (h9 : Predicate25 x) (h10 : Predicate31 x) (h11 : Predicate4 x) (h12 : Predicate6 x) (h13 : Predicate7 x) (h14 : Predicate9 x) : False := by
  unfold Predicate10 at h0
  unfold Predicate11 at h1
  unfold Predicate12 at h2
  unfold Predicate14 at h3
  unfold Predicate15 at h4
  unfold Predicate17 at h5
  unfold Predicate18 at h6
  unfold Predicate2 at h7
  unfold Predicate20 at h8
  unfold Predicate25 at h9
  unfold Predicate31 at h10
  unfold Predicate4 at h11
  unfold Predicate6 at h12
  unfold Predicate7 at h13
  unfold Predicate9 at h14
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
private theorem r3cut4 (x : ℕ→ℚ) (h0 : Predicate11 x) (h1 : Predicate12 x) (h2 : Predicate14 x) (h3 : Predicate15 x) (h4 : Predicate17 x) (h5 : Predicate18 x) (h6 : Predicate2 x) (h7 : Predicate23 x) (h8 : Predicate25 x) (h9 : Predicate31 x) (h10 : Predicate32 x) (h11 : Predicate4 x) (h12 : Predicate6 x) (h13 : Predicate7 x) (h14 : Predicate8 x) (h15 : Predicate9 x) : False := by
  unfold Predicate11 at h0
  unfold Predicate12 at h1
  unfold Predicate14 at h2
  unfold Predicate15 at h3
  unfold Predicate17 at h4
  unfold Predicate18 at h5
  unfold Predicate2 at h6
  unfold Predicate23 at h7
  unfold Predicate25 at h8
  unfold Predicate31 at h9
  unfold Predicate32 at h10
  unfold Predicate4 at h11
  unfold Predicate6 at h12
  unfold Predicate7 at h13
  unfold Predicate8 at h14
  unfold Predicate9 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem r3cut5 (x : ℕ→ℚ) (h0 : Predicate11 x) (h1 : Predicate12 x) (h2 : Predicate14 x) (h3 : Predicate15 x) (h4 : Predicate17 x) (h5 : Predicate2 x) (h6 : Predicate23 x) (h7 : Predicate25 x) (h8 : Predicate31 x) (h9 : Predicate35 x) (h10 : Predicate36 x) (h11 : Predicate4 x) (h12 : Predicate6 x) (h13 : Predicate7 x) (h14 : Predicate8 x) (h15 : Predicate9 x) (h16 : Total0 x) : False := by
  unfold Predicate11 at h0
  unfold Predicate12 at h1
  unfold Predicate14 at h2
  unfold Predicate15 at h3
  unfold Predicate17 at h4
  unfold Predicate2 at h5
  unfold Predicate23 at h6
  unfold Predicate25 at h7
  unfold Predicate31 at h8
  unfold Predicate35 at h9
  unfold Predicate36 at h10
  unfold Predicate4 at h11
  unfold Predicate6 at h12
  unfold Predicate7 at h13
  unfold Predicate8 at h14
  unfold Predicate9 at h15
  unfold Total0 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut6 (x : ℕ→ℚ) (h0 : Predicate11 x) (h1 : Predicate12 x) (h2 : Predicate13 x) (h3 : Predicate14 x) (h4 : Predicate15 x) (h5 : Predicate16 x) (h6 : Predicate17 x) (h7 : Predicate2 x) (h8 : Predicate21 x) (h9 : Predicate23 x) (h10 : Predicate25 x) (h11 : Predicate33 x) (h12 : Predicate4 x) (h13 : Predicate5 x) (h14 : Predicate6 x) (h15 : Predicate7 x) (h16 : Predicate8 x) (h17 : Total1 x) : False := by
  unfold Predicate11 at h0
  unfold Predicate12 at h1
  unfold Predicate13 at h2
  unfold Predicate14 at h3
  unfold Predicate15 at h4
  unfold Predicate16 at h5
  unfold Predicate17 at h6
  unfold Predicate2 at h7
  unfold Predicate21 at h8
  unfold Predicate23 at h9
  unfold Predicate25 at h10
  unfold Predicate33 at h11
  unfold Predicate4 at h12
  unfold Predicate5 at h13
  unfold Predicate6 at h14
  unfold Predicate7 at h15
  unfold Predicate8 at h16
  unfold Total1 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem r3cut7 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate11 x) (h2 : Predicate12 x) (h3 : Predicate13 x) (h4 : Predicate14 x) (h5 : Predicate15 x) (h6 : Predicate16 x) (h7 : Predicate17 x) (h8 : Predicate18 x) (h9 : Predicate2 x) (h10 : Predicate21 x) (h11 : Predicate23 x) (h12 : Predicate25 x) (h13 : Predicate33 x) (h14 : Predicate4 x) (h15 : Predicate5 x) (h16 : Predicate6 x) (h17 : Predicate8 x) (h18 : Total2 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate11 at h1
  unfold Predicate12 at h2
  unfold Predicate13 at h3
  unfold Predicate14 at h4
  unfold Predicate15 at h5
  unfold Predicate16 at h6
  unfold Predicate17 at h7
  unfold Predicate18 at h8
  unfold Predicate2 at h9
  unfold Predicate21 at h10
  unfold Predicate23 at h11
  unfold Predicate25 at h12
  unfold Predicate33 at h13
  unfold Predicate4 at h14
  unfold Predicate5 at h15
  unfold Predicate6 at h16
  unfold Predicate8 at h17
  unfold Total2 at h18
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]
private theorem r3cut8 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate11 x) (h2 : Predicate12 x) (h3 : Predicate13 x) (h4 : Predicate14 x) (h5 : Predicate15 x) (h6 : Predicate16 x) (h7 : Predicate17 x) (h8 : Predicate18 x) (h9 : Predicate2 x) (h10 : Predicate21 x) (h11 : Predicate23 x) (h12 : Predicate25 x) (h13 : Predicate31 x) (h14 : Predicate4 x) (h15 : Predicate5 x) (h16 : Predicate6 x) (h17 : Predicate8 x) (h18 : Predicate9 x) (h19 : Total3 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate11 at h1
  unfold Predicate12 at h2
  unfold Predicate13 at h3
  unfold Predicate14 at h4
  unfold Predicate15 at h5
  unfold Predicate16 at h6
  unfold Predicate17 at h7
  unfold Predicate18 at h8
  unfold Predicate2 at h9
  unfold Predicate21 at h10
  unfold Predicate23 at h11
  unfold Predicate25 at h12
  unfold Predicate31 at h13
  unfold Predicate4 at h14
  unfold Predicate5 at h15
  unfold Predicate6 at h16
  unfold Predicate8 at h17
  unfold Predicate9 at h18
  unfold Total3 at h19
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19]
private theorem r3cut9 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate11 x) (h2 : Predicate12 x) (h3 : Predicate13 x) (h4 : Predicate14 x) (h5 : Predicate15 x) (h6 : Predicate17 x) (h7 : Predicate18 x) (h8 : Predicate2 x) (h9 : Predicate21 x) (h10 : Predicate23 x) (h11 : Predicate25 x) (h12 : Predicate33 x) (h13 : Predicate35 x) (h14 : Predicate36 x) (h15 : Predicate4 x) (h16 : Predicate5 x) (h17 : Predicate6 x) (h18 : Predicate8 x) (h19 : Total4 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate11 at h1
  unfold Predicate12 at h2
  unfold Predicate13 at h3
  unfold Predicate14 at h4
  unfold Predicate15 at h5
  unfold Predicate17 at h6
  unfold Predicate18 at h7
  unfold Predicate2 at h8
  unfold Predicate21 at h9
  unfold Predicate23 at h10
  unfold Predicate25 at h11
  unfold Predicate33 at h12
  unfold Predicate35 at h13
  unfold Predicate36 at h14
  unfold Predicate4 at h15
  unfold Predicate5 at h16
  unfold Predicate6 at h17
  unfold Predicate8 at h18
  unfold Total4 at h19
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19]
private theorem r3cut10 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate11 x) (h2 : Predicate12 x) (h3 : Predicate13 x) (h4 : Predicate14 x) (h5 : Predicate15 x) (h6 : Predicate16 x) (h7 : Predicate17 x) (h8 : Predicate18 x) (h9 : Predicate2 x) (h10 : Predicate21 x) (h11 : Predicate23 x) (h12 : Predicate25 x) (h13 : Predicate33 x) (h14 : Predicate4 x) (h15 : Predicate5 x) (h16 : Predicate6 x) (h17 : Predicate8 x) (h18 : Total5 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate11 at h1
  unfold Predicate12 at h2
  unfold Predicate13 at h3
  unfold Predicate14 at h4
  unfold Predicate15 at h5
  unfold Predicate16 at h6
  unfold Predicate17 at h7
  unfold Predicate18 at h8
  unfold Predicate2 at h9
  unfold Predicate21 at h10
  unfold Predicate23 at h11
  unfold Predicate25 at h12
  unfold Predicate33 at h13
  unfold Predicate4 at h14
  unfold Predicate5 at h15
  unfold Predicate6 at h16
  unfold Predicate8 at h17
  unfold Total5 at h18
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]
private theorem r3cut11 (x : ℕ→ℚ) (h0 : Predicate11 x) (h1 : Predicate12 x) (h2 : Predicate14 x) (h3 : Predicate15 x) (h4 : Predicate17 x) (h5 : Predicate2 x) (h6 : Predicate23 x) (h7 : Predicate25 x) (h8 : Predicate31 x) (h9 : Predicate35 x) (h10 : Predicate36 x) (h11 : Predicate4 x) (h12 : Predicate5 x) (h13 : Predicate6 x) (h14 : Predicate7 x) (h15 : Predicate8 x) (h16 : Predicate9 x) (h17 : Total1 x) : False := by
  unfold Predicate11 at h0
  unfold Predicate12 at h1
  unfold Predicate14 at h2
  unfold Predicate15 at h3
  unfold Predicate17 at h4
  unfold Predicate2 at h5
  unfold Predicate23 at h6
  unfold Predicate25 at h7
  unfold Predicate31 at h8
  unfold Predicate35 at h9
  unfold Predicate36 at h10
  unfold Predicate4 at h11
  unfold Predicate5 at h12
  unfold Predicate6 at h13
  unfold Predicate7 at h14
  unfold Predicate8 at h15
  unfold Predicate9 at h16
  unfold Total1 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem r3cut12 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate11 x) (h2 : Predicate12 x) (h3 : Predicate13 x) (h4 : Predicate14 x) (h5 : Predicate15 x) (h6 : Predicate17 x) (h7 : Predicate18 x) (h8 : Predicate2 x) (h9 : Predicate22 x) (h10 : Predicate23 x) (h11 : Predicate25 x) (h12 : Predicate33 x) (h13 : Predicate35 x) (h14 : Predicate36 x) (h15 : Predicate4 x) (h16 : Predicate5 x) (h17 : Predicate6 x) (h18 : Predicate8 x) (h19 : Predicate9 x) (h20 : Total2 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate11 at h1
  unfold Predicate12 at h2
  unfold Predicate13 at h3
  unfold Predicate14 at h4
  unfold Predicate15 at h5
  unfold Predicate17 at h6
  unfold Predicate18 at h7
  unfold Predicate2 at h8
  unfold Predicate22 at h9
  unfold Predicate23 at h10
  unfold Predicate25 at h11
  unfold Predicate33 at h12
  unfold Predicate35 at h13
  unfold Predicate36 at h14
  unfold Predicate4 at h15
  unfold Predicate5 at h16
  unfold Predicate6 at h17
  unfold Predicate8 at h18
  unfold Predicate9 at h19
  unfold Total2 at h20
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20]
private theorem r3cut13 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate11 x) (h2 : Predicate12 x) (h3 : Predicate13 x) (h4 : Predicate14 x) (h5 : Predicate15 x) (h6 : Predicate16 x) (h7 : Predicate17 x) (h8 : Predicate18 x) (h9 : Predicate2 x) (h10 : Predicate22 x) (h11 : Predicate23 x) (h12 : Predicate25 x) (h13 : Predicate33 x) (h14 : Predicate4 x) (h15 : Predicate5 x) (h16 : Predicate6 x) (h17 : Predicate8 x) (h18 : Predicate9 x) (h19 : Total3 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate11 at h1
  unfold Predicate12 at h2
  unfold Predicate13 at h3
  unfold Predicate14 at h4
  unfold Predicate15 at h5
  unfold Predicate16 at h6
  unfold Predicate17 at h7
  unfold Predicate18 at h8
  unfold Predicate2 at h9
  unfold Predicate22 at h10
  unfold Predicate23 at h11
  unfold Predicate25 at h12
  unfold Predicate33 at h13
  unfold Predicate4 at h14
  unfold Predicate5 at h15
  unfold Predicate6 at h16
  unfold Predicate8 at h17
  unfold Predicate9 at h18
  unfold Total3 at h19
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19]
private theorem r3cut14 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate11 x) (h2 : Predicate12 x) (h3 : Predicate13 x) (h4 : Predicate14 x) (h5 : Predicate15 x) (h6 : Predicate17 x) (h7 : Predicate18 x) (h8 : Predicate2 x) (h9 : Predicate22 x) (h10 : Predicate23 x) (h11 : Predicate25 x) (h12 : Predicate33 x) (h13 : Predicate35 x) (h14 : Predicate36 x) (h15 : Predicate4 x) (h16 : Predicate5 x) (h17 : Predicate6 x) (h18 : Predicate8 x) (h19 : Predicate9 x) (h20 : Total4 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate11 at h1
  unfold Predicate12 at h2
  unfold Predicate13 at h3
  unfold Predicate14 at h4
  unfold Predicate15 at h5
  unfold Predicate17 at h6
  unfold Predicate18 at h7
  unfold Predicate2 at h8
  unfold Predicate22 at h9
  unfold Predicate23 at h10
  unfold Predicate25 at h11
  unfold Predicate33 at h12
  unfold Predicate35 at h13
  unfold Predicate36 at h14
  unfold Predicate4 at h15
  unfold Predicate5 at h16
  unfold Predicate6 at h17
  unfold Predicate8 at h18
  unfold Predicate9 at h19
  unfold Total4 at h20
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20]
private theorem r3cut15 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate11 x) (h2 : Predicate12 x) (h3 : Predicate13 x) (h4 : Predicate14 x) (h5 : Predicate15 x) (h6 : Predicate16 x) (h7 : Predicate17 x) (h8 : Predicate18 x) (h9 : Predicate2 x) (h10 : Predicate22 x) (h11 : Predicate23 x) (h12 : Predicate25 x) (h13 : Predicate33 x) (h14 : Predicate4 x) (h15 : Predicate5 x) (h16 : Predicate6 x) (h17 : Predicate8 x) (h18 : Predicate9 x) (h19 : Total5 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate11 at h1
  unfold Predicate12 at h2
  unfold Predicate13 at h3
  unfold Predicate14 at h4
  unfold Predicate15 at h5
  unfold Predicate16 at h6
  unfold Predicate17 at h7
  unfold Predicate18 at h8
  unfold Predicate2 at h9
  unfold Predicate22 at h10
  unfold Predicate23 at h11
  unfold Predicate25 at h12
  unfold Predicate33 at h13
  unfold Predicate4 at h14
  unfold Predicate5 at h15
  unfold Predicate6 at h16
  unfold Predicate8 at h17
  unfold Predicate9 at h18
  unfold Total5 at h19
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19]
private theorem r3cut16 (x : ℕ→ℚ) (h0 : Predicate11 x) (h1 : Predicate12 x) (h2 : Predicate14 x) (h3 : Predicate15 x) (h4 : Predicate17 x) (h5 : Predicate18 x) (h6 : Predicate2 x) (h7 : Predicate24 x) (h8 : Predicate25 x) (h9 : Predicate31 x) (h10 : Predicate4 x) (h11 : Predicate6 x) (h12 : Predicate7 x) (h13 : Predicate9 x) : False := by
  unfold Predicate11 at h0
  unfold Predicate12 at h1
  unfold Predicate14 at h2
  unfold Predicate15 at h3
  unfold Predicate17 at h4
  unfold Predicate18 at h5
  unfold Predicate2 at h6
  unfold Predicate24 at h7
  unfold Predicate25 at h8
  unfold Predicate31 at h9
  unfold Predicate4 at h10
  unfold Predicate6 at h11
  unfold Predicate7 at h12
  unfold Predicate9 at h13
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
private theorem r3cut17 (x : ℕ→ℚ) (h0 : Predicate10 x) (h1 : Predicate11 x) (h2 : Predicate14 x) (h3 : Predicate15 x) (h4 : Predicate17 x) (h5 : Predicate19 x) (h6 : Predicate2 x) (h7 : Predicate20 x) (h8 : Predicate26 x) (h9 : Predicate31 x) (h10 : Predicate4 x) (h11 : Predicate5 x) (h12 : Predicate6 x) (h13 : Predicate7 x) (h14 : Predicate9 x) : False := by
  unfold Predicate10 at h0
  unfold Predicate11 at h1
  unfold Predicate14 at h2
  unfold Predicate15 at h3
  unfold Predicate17 at h4
  unfold Predicate19 at h5
  unfold Predicate2 at h6
  unfold Predicate20 at h7
  unfold Predicate26 at h8
  unfold Predicate31 at h9
  unfold Predicate4 at h10
  unfold Predicate5 at h11
  unfold Predicate6 at h12
  unfold Predicate7 at h13
  unfold Predicate9 at h14
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
private theorem r3cut18 (x : ℕ→ℚ) (h0 : Predicate10 x) (h1 : Predicate11 x) (h2 : Predicate14 x) (h3 : Predicate15 x) (h4 : Predicate17 x) (h5 : Predicate19 x) (h6 : Predicate2 x) (h7 : Predicate23 x) (h8 : Predicate26 x) (h9 : Predicate31 x) (h10 : Predicate4 x) (h11 : Predicate5 x) (h12 : Predicate6 x) (h13 : Predicate7 x) (h14 : Predicate8 x) (h15 : Predicate9 x) : False := by
  unfold Predicate10 at h0
  unfold Predicate11 at h1
  unfold Predicate14 at h2
  unfold Predicate15 at h3
  unfold Predicate17 at h4
  unfold Predicate19 at h5
  unfold Predicate2 at h6
  unfold Predicate23 at h7
  unfold Predicate26 at h8
  unfold Predicate31 at h9
  unfold Predicate4 at h10
  unfold Predicate5 at h11
  unfold Predicate6 at h12
  unfold Predicate7 at h13
  unfold Predicate8 at h14
  unfold Predicate9 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem r3cut19 (x : ℕ→ℚ) (h0 : Predicate10 x) (h1 : Predicate11 x) (h2 : Predicate14 x) (h3 : Predicate15 x) (h4 : Predicate17 x) (h5 : Predicate19 x) (h6 : Predicate2 x) (h7 : Predicate24 x) (h8 : Predicate26 x) (h9 : Predicate31 x) (h10 : Predicate4 x) (h11 : Predicate5 x) (h12 : Predicate6 x) (h13 : Predicate7 x) (h14 : Predicate9 x) : False := by
  unfold Predicate10 at h0
  unfold Predicate11 at h1
  unfold Predicate14 at h2
  unfold Predicate15 at h3
  unfold Predicate17 at h4
  unfold Predicate19 at h5
  unfold Predicate2 at h6
  unfold Predicate24 at h7
  unfold Predicate26 at h8
  unfold Predicate31 at h9
  unfold Predicate4 at h10
  unfold Predicate5 at h11
  unfold Predicate6 at h12
  unfold Predicate7 at h13
  unfold Predicate9 at h14
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
private theorem r3cut20 (x : ℕ→ℚ) (h0 : Predicate10 x) (h1 : Predicate11 x) (h2 : Predicate12 x) (h3 : Predicate14 x) (h4 : Predicate15 x) (h5 : Predicate17 x) (h6 : Predicate2 x) (h7 : Predicate20 x) (h8 : Predicate25 x) (h9 : Predicate26 x) (h10 : Predicate31 x) (h11 : Predicate4 x) (h12 : Predicate5 x) (h13 : Predicate6 x) (h14 : Predicate7 x) (h15 : Predicate9 x) : False := by
  unfold Predicate10 at h0
  unfold Predicate11 at h1
  unfold Predicate12 at h2
  unfold Predicate14 at h3
  unfold Predicate15 at h4
  unfold Predicate17 at h5
  unfold Predicate2 at h6
  unfold Predicate20 at h7
  unfold Predicate25 at h8
  unfold Predicate26 at h9
  unfold Predicate31 at h10
  unfold Predicate4 at h11
  unfold Predicate5 at h12
  unfold Predicate6 at h13
  unfold Predicate7 at h14
  unfold Predicate9 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem r3cut21 (x : ℕ→ℚ) (h0 : Predicate11 x) (h1 : Predicate12 x) (h2 : Predicate14 x) (h3 : Predicate15 x) (h4 : Predicate17 x) (h5 : Predicate2 x) (h6 : Predicate23 x) (h7 : Predicate25 x) (h8 : Predicate26 x) (h9 : Predicate31 x) (h10 : Predicate32 x) (h11 : Predicate4 x) (h12 : Predicate5 x) (h13 : Predicate6 x) (h14 : Predicate7 x) (h15 : Predicate8 x) (h16 : Predicate9 x) : False := by
  unfold Predicate11 at h0
  unfold Predicate12 at h1
  unfold Predicate14 at h2
  unfold Predicate15 at h3
  unfold Predicate17 at h4
  unfold Predicate2 at h5
  unfold Predicate23 at h6
  unfold Predicate25 at h7
  unfold Predicate26 at h8
  unfold Predicate31 at h9
  unfold Predicate32 at h10
  unfold Predicate4 at h11
  unfold Predicate5 at h12
  unfold Predicate6 at h13
  unfold Predicate7 at h14
  unfold Predicate8 at h15
  unfold Predicate9 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut22 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate10 x) (h3 : Predicate11 x) (h4 : Predicate12 x) (h5 : Predicate13 x) (h6 : Predicate14 x) (h7 : Predicate15 x) (h8 : Predicate16 x) (h9 : Predicate17 x) (h10 : Predicate2 x) (h11 : Predicate21 x) (h12 : Predicate23 x) (h13 : Predicate25 x) (h14 : Predicate3 x) (h15 : Predicate5 x) (h16 : Predicate6 x) (h17 : Total2 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate1 at h1
  unfold Predicate10 at h2
  unfold Predicate11 at h3
  unfold Predicate12 at h4
  unfold Predicate13 at h5
  unfold Predicate14 at h6
  unfold Predicate15 at h7
  unfold Predicate16 at h8
  unfold Predicate17 at h9
  unfold Predicate2 at h10
  unfold Predicate21 at h11
  unfold Predicate23 at h12
  unfold Predicate25 at h13
  unfold Predicate3 at h14
  unfold Predicate5 at h15
  unfold Predicate6 at h16
  unfold Total2 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem r3cut23 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate11 x) (h2 : Predicate12 x) (h3 : Predicate13 x) (h4 : Predicate14 x) (h5 : Predicate15 x) (h6 : Predicate17 x) (h7 : Predicate2 x) (h8 : Predicate21 x) (h9 : Predicate23 x) (h10 : Predicate25 x) (h11 : Predicate26 x) (h12 : Predicate33 x) (h13 : Predicate35 x) (h14 : Predicate36 x) (h15 : Predicate4 x) (h16 : Predicate5 x) (h17 : Predicate6 x) (h18 : Predicate8 x) (h19 : Total3 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate11 at h1
  unfold Predicate12 at h2
  unfold Predicate13 at h3
  unfold Predicate14 at h4
  unfold Predicate15 at h5
  unfold Predicate17 at h6
  unfold Predicate2 at h7
  unfold Predicate21 at h8
  unfold Predicate23 at h9
  unfold Predicate25 at h10
  unfold Predicate26 at h11
  unfold Predicate33 at h12
  unfold Predicate35 at h13
  unfold Predicate36 at h14
  unfold Predicate4 at h15
  unfold Predicate5 at h16
  unfold Predicate6 at h17
  unfold Predicate8 at h18
  unfold Total3 at h19
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19]
private theorem r3cut24 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate11 x) (h2 : Predicate12 x) (h3 : Predicate13 x) (h4 : Predicate14 x) (h5 : Predicate15 x) (h6 : Predicate16 x) (h7 : Predicate17 x) (h8 : Predicate2 x) (h9 : Predicate21 x) (h10 : Predicate23 x) (h11 : Predicate25 x) (h12 : Predicate26 x) (h13 : Predicate33 x) (h14 : Predicate4 x) (h15 : Predicate5 x) (h16 : Predicate6 x) (h17 : Predicate8 x) (h18 : Total4 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate11 at h1
  unfold Predicate12 at h2
  unfold Predicate13 at h3
  unfold Predicate14 at h4
  unfold Predicate15 at h5
  unfold Predicate16 at h6
  unfold Predicate17 at h7
  unfold Predicate2 at h8
  unfold Predicate21 at h9
  unfold Predicate23 at h10
  unfold Predicate25 at h11
  unfold Predicate26 at h12
  unfold Predicate33 at h13
  unfold Predicate4 at h14
  unfold Predicate5 at h15
  unfold Predicate6 at h16
  unfold Predicate8 at h17
  unfold Total4 at h18
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]
private theorem r3cut25 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate11 x) (h2 : Predicate12 x) (h3 : Predicate13 x) (h4 : Predicate14 x) (h5 : Predicate15 x) (h6 : Predicate16 x) (h7 : Predicate17 x) (h8 : Predicate2 x) (h9 : Predicate21 x) (h10 : Predicate23 x) (h11 : Predicate25 x) (h12 : Predicate26 x) (h13 : Predicate33 x) (h14 : Predicate4 x) (h15 : Predicate5 x) (h16 : Predicate6 x) (h17 : Predicate8 x) (h18 : Total5 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate11 at h1
  unfold Predicate12 at h2
  unfold Predicate13 at h3
  unfold Predicate14 at h4
  unfold Predicate15 at h5
  unfold Predicate16 at h6
  unfold Predicate17 at h7
  unfold Predicate2 at h8
  unfold Predicate21 at h9
  unfold Predicate23 at h10
  unfold Predicate25 at h11
  unfold Predicate26 at h12
  unfold Predicate33 at h13
  unfold Predicate4 at h14
  unfold Predicate5 at h15
  unfold Predicate6 at h16
  unfold Predicate8 at h17
  unfold Total5 at h18
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]
private theorem r3cut26 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate11 x) (h2 : Predicate12 x) (h3 : Predicate13 x) (h4 : Predicate14 x) (h5 : Predicate15 x) (h6 : Predicate17 x) (h7 : Predicate2 x) (h8 : Predicate22 x) (h9 : Predicate23 x) (h10 : Predicate25 x) (h11 : Predicate26 x) (h12 : Predicate33 x) (h13 : Predicate35 x) (h14 : Predicate36 x) (h15 : Predicate4 x) (h16 : Predicate5 x) (h17 : Predicate6 x) (h18 : Predicate8 x) (h19 : Predicate9 x) (h20 : Total2 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate11 at h1
  unfold Predicate12 at h2
  unfold Predicate13 at h3
  unfold Predicate14 at h4
  unfold Predicate15 at h5
  unfold Predicate17 at h6
  unfold Predicate2 at h7
  unfold Predicate22 at h8
  unfold Predicate23 at h9
  unfold Predicate25 at h10
  unfold Predicate26 at h11
  unfold Predicate33 at h12
  unfold Predicate35 at h13
  unfold Predicate36 at h14
  unfold Predicate4 at h15
  unfold Predicate5 at h16
  unfold Predicate6 at h17
  unfold Predicate8 at h18
  unfold Predicate9 at h19
  unfold Total2 at h20
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20]
private theorem r3cut27 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate10 x) (h2 : Predicate11 x) (h3 : Predicate12 x) (h4 : Predicate13 x) (h5 : Predicate14 x) (h6 : Predicate15 x) (h7 : Predicate16 x) (h8 : Predicate17 x) (h9 : Predicate2 x) (h10 : Predicate22 x) (h11 : Predicate23 x) (h12 : Predicate25 x) (h13 : Predicate26 x) (h14 : Predicate4 x) (h15 : Predicate5 x) (h16 : Predicate6 x) (h17 : Predicate9 x) (h18 : Total3 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate10 at h1
  unfold Predicate11 at h2
  unfold Predicate12 at h3
  unfold Predicate13 at h4
  unfold Predicate14 at h5
  unfold Predicate15 at h6
  unfold Predicate16 at h7
  unfold Predicate17 at h8
  unfold Predicate2 at h9
  unfold Predicate22 at h10
  unfold Predicate23 at h11
  unfold Predicate25 at h12
  unfold Predicate26 at h13
  unfold Predicate4 at h14
  unfold Predicate5 at h15
  unfold Predicate6 at h16
  unfold Predicate9 at h17
  unfold Total3 at h18
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18]
private theorem r3cut28 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate11 x) (h2 : Predicate12 x) (h3 : Predicate13 x) (h4 : Predicate14 x) (h5 : Predicate15 x) (h6 : Predicate17 x) (h7 : Predicate2 x) (h8 : Predicate22 x) (h9 : Predicate23 x) (h10 : Predicate25 x) (h11 : Predicate26 x) (h12 : Predicate33 x) (h13 : Predicate35 x) (h14 : Predicate36 x) (h15 : Predicate4 x) (h16 : Predicate5 x) (h17 : Predicate6 x) (h18 : Predicate8 x) (h19 : Predicate9 x) (h20 : Total4 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate11 at h1
  unfold Predicate12 at h2
  unfold Predicate13 at h3
  unfold Predicate14 at h4
  unfold Predicate15 at h5
  unfold Predicate17 at h6
  unfold Predicate2 at h7
  unfold Predicate22 at h8
  unfold Predicate23 at h9
  unfold Predicate25 at h10
  unfold Predicate26 at h11
  unfold Predicate33 at h12
  unfold Predicate35 at h13
  unfold Predicate36 at h14
  unfold Predicate4 at h15
  unfold Predicate5 at h16
  unfold Predicate6 at h17
  unfold Predicate8 at h18
  unfold Predicate9 at h19
  unfold Total4 at h20
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20]
private theorem r3cut29 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate11 x) (h2 : Predicate12 x) (h3 : Predicate13 x) (h4 : Predicate14 x) (h5 : Predicate15 x) (h6 : Predicate16 x) (h7 : Predicate17 x) (h8 : Predicate2 x) (h9 : Predicate22 x) (h10 : Predicate23 x) (h11 : Predicate25 x) (h12 : Predicate26 x) (h13 : Predicate33 x) (h14 : Predicate4 x) (h15 : Predicate5 x) (h16 : Predicate6 x) (h17 : Predicate8 x) (h18 : Predicate9 x) (h19 : Total5 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate11 at h1
  unfold Predicate12 at h2
  unfold Predicate13 at h3
  unfold Predicate14 at h4
  unfold Predicate15 at h5
  unfold Predicate16 at h6
  unfold Predicate17 at h7
  unfold Predicate2 at h8
  unfold Predicate22 at h9
  unfold Predicate23 at h10
  unfold Predicate25 at h11
  unfold Predicate26 at h12
  unfold Predicate33 at h13
  unfold Predicate4 at h14
  unfold Predicate5 at h15
  unfold Predicate6 at h16
  unfold Predicate8 at h17
  unfold Predicate9 at h18
  unfold Total5 at h19
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19]
private theorem r3cut30 (x : ℕ→ℚ) (h0 : Predicate11 x) (h1 : Predicate12 x) (h2 : Predicate14 x) (h3 : Predicate15 x) (h4 : Predicate17 x) (h5 : Predicate2 x) (h6 : Predicate24 x) (h7 : Predicate25 x) (h8 : Predicate26 x) (h9 : Predicate31 x) (h10 : Predicate4 x) (h11 : Predicate5 x) (h12 : Predicate6 x) (h13 : Predicate7 x) (h14 : Predicate9 x) : False := by
  unfold Predicate11 at h0
  unfold Predicate12 at h1
  unfold Predicate14 at h2
  unfold Predicate15 at h3
  unfold Predicate17 at h4
  unfold Predicate2 at h5
  unfold Predicate24 at h6
  unfold Predicate25 at h7
  unfold Predicate26 at h8
  unfold Predicate31 at h9
  unfold Predicate4 at h10
  unfold Predicate5 at h11
  unfold Predicate6 at h12
  unfold Predicate7 at h13
  unfold Predicate9 at h14
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
private theorem r3cut31 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate10 x) (h3 : Predicate11 x) (h4 : Predicate14 x) (h5 : Predicate15 x) (h6 : Predicate17 x) (h7 : Predicate19 x) (h8 : Predicate2 x) (h9 : Predicate20 x) (h10 : Predicate27 x) (h11 : Predicate3 x) (h12 : Predicate31 x) (h13 : Predicate5 x) (h14 : Predicate6 x) (h15 : Predicate9 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate1 at h1
  unfold Predicate10 at h2
  unfold Predicate11 at h3
  unfold Predicate14 at h4
  unfold Predicate15 at h5
  unfold Predicate17 at h6
  unfold Predicate19 at h7
  unfold Predicate2 at h8
  unfold Predicate20 at h9
  unfold Predicate27 at h10
  unfold Predicate3 at h11
  unfold Predicate31 at h12
  unfold Predicate5 at h13
  unfold Predicate6 at h14
  unfold Predicate9 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem r3cut32 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate10 x) (h3 : Predicate11 x) (h4 : Predicate14 x) (h5 : Predicate15 x) (h6 : Predicate17 x) (h7 : Predicate19 x) (h8 : Predicate2 x) (h9 : Predicate23 x) (h10 : Predicate27 x) (h11 : Predicate3 x) (h12 : Predicate31 x) (h13 : Predicate5 x) (h14 : Predicate6 x) (h15 : Predicate8 x) (h16 : Predicate9 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate1 at h1
  unfold Predicate10 at h2
  unfold Predicate11 at h3
  unfold Predicate14 at h4
  unfold Predicate15 at h5
  unfold Predicate17 at h6
  unfold Predicate19 at h7
  unfold Predicate2 at h8
  unfold Predicate23 at h9
  unfold Predicate27 at h10
  unfold Predicate3 at h11
  unfold Predicate31 at h12
  unfold Predicate5 at h13
  unfold Predicate6 at h14
  unfold Predicate8 at h15
  unfold Predicate9 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut33 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate10 x) (h3 : Predicate11 x) (h4 : Predicate14 x) (h5 : Predicate15 x) (h6 : Predicate17 x) (h7 : Predicate19 x) (h8 : Predicate2 x) (h9 : Predicate24 x) (h10 : Predicate27 x) (h11 : Predicate3 x) (h12 : Predicate31 x) (h13 : Predicate5 x) (h14 : Predicate6 x) (h15 : Predicate9 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate1 at h1
  unfold Predicate10 at h2
  unfold Predicate11 at h3
  unfold Predicate14 at h4
  unfold Predicate15 at h5
  unfold Predicate17 at h6
  unfold Predicate19 at h7
  unfold Predicate2 at h8
  unfold Predicate24 at h9
  unfold Predicate27 at h10
  unfold Predicate3 at h11
  unfold Predicate31 at h12
  unfold Predicate5 at h13
  unfold Predicate6 at h14
  unfold Predicate9 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem r3cut34 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate10 x) (h3 : Predicate11 x) (h4 : Predicate12 x) (h5 : Predicate14 x) (h6 : Predicate15 x) (h7 : Predicate17 x) (h8 : Predicate2 x) (h9 : Predicate20 x) (h10 : Predicate25 x) (h11 : Predicate27 x) (h12 : Predicate3 x) (h13 : Predicate31 x) (h14 : Predicate5 x) (h15 : Predicate6 x) (h16 : Predicate9 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate1 at h1
  unfold Predicate10 at h2
  unfold Predicate11 at h3
  unfold Predicate12 at h4
  unfold Predicate14 at h5
  unfold Predicate15 at h6
  unfold Predicate17 at h7
  unfold Predicate2 at h8
  unfold Predicate20 at h9
  unfold Predicate25 at h10
  unfold Predicate27 at h11
  unfold Predicate3 at h12
  unfold Predicate31 at h13
  unfold Predicate5 at h14
  unfold Predicate6 at h15
  unfold Predicate9 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut35 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate11 x) (h3 : Predicate12 x) (h4 : Predicate13 x) (h5 : Predicate14 x) (h6 : Predicate15 x) (h7 : Predicate16 x) (h8 : Predicate17 x) (h9 : Predicate2 x) (h10 : Predicate21 x) (h11 : Predicate23 x) (h12 : Predicate25 x) (h13 : Predicate27 x) (h14 : Predicate3 x) (h15 : Predicate31 x) (h16 : Predicate5 x) (h17 : Predicate6 x) (h18 : Predicate8 x) (h19 : Predicate9 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate1 at h1
  unfold Predicate11 at h2
  unfold Predicate12 at h3
  unfold Predicate13 at h4
  unfold Predicate14 at h5
  unfold Predicate15 at h6
  unfold Predicate16 at h7
  unfold Predicate17 at h8
  unfold Predicate2 at h9
  unfold Predicate21 at h10
  unfold Predicate23 at h11
  unfold Predicate25 at h12
  unfold Predicate27 at h13
  unfold Predicate3 at h14
  unfold Predicate31 at h15
  unfold Predicate5 at h16
  unfold Predicate6 at h17
  unfold Predicate8 at h18
  unfold Predicate9 at h19
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19]
private theorem r3cut36 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate11 x) (h3 : Predicate12 x) (h4 : Predicate13 x) (h5 : Predicate14 x) (h6 : Predicate15 x) (h7 : Predicate16 x) (h8 : Predicate17 x) (h9 : Predicate2 x) (h10 : Predicate22 x) (h11 : Predicate23 x) (h12 : Predicate25 x) (h13 : Predicate27 x) (h14 : Predicate3 x) (h15 : Predicate31 x) (h16 : Predicate5 x) (h17 : Predicate6 x) (h18 : Predicate8 x) (h19 : Predicate9 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate1 at h1
  unfold Predicate11 at h2
  unfold Predicate12 at h3
  unfold Predicate13 at h4
  unfold Predicate14 at h5
  unfold Predicate15 at h6
  unfold Predicate16 at h7
  unfold Predicate17 at h8
  unfold Predicate2 at h9
  unfold Predicate22 at h10
  unfold Predicate23 at h11
  unfold Predicate25 at h12
  unfold Predicate27 at h13
  unfold Predicate3 at h14
  unfold Predicate31 at h15
  unfold Predicate5 at h16
  unfold Predicate6 at h17
  unfold Predicate8 at h18
  unfold Predicate9 at h19
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19]
private theorem r3cut37 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate11 x) (h3 : Predicate12 x) (h4 : Predicate14 x) (h5 : Predicate15 x) (h6 : Predicate17 x) (h7 : Predicate2 x) (h8 : Predicate24 x) (h9 : Predicate25 x) (h10 : Predicate27 x) (h11 : Predicate3 x) (h12 : Predicate31 x) (h13 : Predicate5 x) (h14 : Predicate6 x) (h15 : Predicate9 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate1 at h1
  unfold Predicate11 at h2
  unfold Predicate12 at h3
  unfold Predicate14 at h4
  unfold Predicate15 at h5
  unfold Predicate17 at h6
  unfold Predicate2 at h7
  unfold Predicate24 at h8
  unfold Predicate25 at h9
  unfold Predicate27 at h10
  unfold Predicate3 at h11
  unfold Predicate31 at h12
  unfold Predicate5 at h13
  unfold Predicate6 at h14
  unfold Predicate9 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem r3cut38 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate10 x) (h3 : Predicate11 x) (h4 : Predicate14 x) (h5 : Predicate15 x) (h6 : Predicate17 x) (h7 : Predicate19 x) (h8 : Predicate2 x) (h9 : Predicate20 x) (h10 : Predicate28 x) (h11 : Predicate3 x) (h12 : Predicate31 x) (h13 : Predicate5 x) (h14 : Predicate6 x) (h15 : Predicate9 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate1 at h1
  unfold Predicate10 at h2
  unfold Predicate11 at h3
  unfold Predicate14 at h4
  unfold Predicate15 at h5
  unfold Predicate17 at h6
  unfold Predicate19 at h7
  unfold Predicate2 at h8
  unfold Predicate20 at h9
  unfold Predicate28 at h10
  unfold Predicate3 at h11
  unfold Predicate31 at h12
  unfold Predicate5 at h13
  unfold Predicate6 at h14
  unfold Predicate9 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem r3cut39 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate10 x) (h3 : Predicate11 x) (h4 : Predicate14 x) (h5 : Predicate15 x) (h6 : Predicate17 x) (h7 : Predicate19 x) (h8 : Predicate2 x) (h9 : Predicate23 x) (h10 : Predicate28 x) (h11 : Predicate3 x) (h12 : Predicate31 x) (h13 : Predicate5 x) (h14 : Predicate6 x) (h15 : Predicate8 x) (h16 : Predicate9 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate1 at h1
  unfold Predicate10 at h2
  unfold Predicate11 at h3
  unfold Predicate14 at h4
  unfold Predicate15 at h5
  unfold Predicate17 at h6
  unfold Predicate19 at h7
  unfold Predicate2 at h8
  unfold Predicate23 at h9
  unfold Predicate28 at h10
  unfold Predicate3 at h11
  unfold Predicate31 at h12
  unfold Predicate5 at h13
  unfold Predicate6 at h14
  unfold Predicate8 at h15
  unfold Predicate9 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut40 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate10 x) (h3 : Predicate11 x) (h4 : Predicate14 x) (h5 : Predicate15 x) (h6 : Predicate17 x) (h7 : Predicate19 x) (h8 : Predicate2 x) (h9 : Predicate24 x) (h10 : Predicate28 x) (h11 : Predicate3 x) (h12 : Predicate31 x) (h13 : Predicate5 x) (h14 : Predicate6 x) (h15 : Predicate9 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate1 at h1
  unfold Predicate10 at h2
  unfold Predicate11 at h3
  unfold Predicate14 at h4
  unfold Predicate15 at h5
  unfold Predicate17 at h6
  unfold Predicate19 at h7
  unfold Predicate2 at h8
  unfold Predicate24 at h9
  unfold Predicate28 at h10
  unfold Predicate3 at h11
  unfold Predicate31 at h12
  unfold Predicate5 at h13
  unfold Predicate6 at h14
  unfold Predicate9 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem r3cut41 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate10 x) (h3 : Predicate11 x) (h4 : Predicate12 x) (h5 : Predicate14 x) (h6 : Predicate15 x) (h7 : Predicate17 x) (h8 : Predicate2 x) (h9 : Predicate20 x) (h10 : Predicate25 x) (h11 : Predicate28 x) (h12 : Predicate3 x) (h13 : Predicate31 x) (h14 : Predicate5 x) (h15 : Predicate6 x) (h16 : Predicate9 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate1 at h1
  unfold Predicate10 at h2
  unfold Predicate11 at h3
  unfold Predicate12 at h4
  unfold Predicate14 at h5
  unfold Predicate15 at h6
  unfold Predicate17 at h7
  unfold Predicate2 at h8
  unfold Predicate20 at h9
  unfold Predicate25 at h10
  unfold Predicate28 at h11
  unfold Predicate3 at h12
  unfold Predicate31 at h13
  unfold Predicate5 at h14
  unfold Predicate6 at h15
  unfold Predicate9 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut42 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate10 x) (h3 : Predicate11 x) (h4 : Predicate12 x) (h5 : Predicate13 x) (h6 : Predicate14 x) (h7 : Predicate15 x) (h8 : Predicate16 x) (h9 : Predicate17 x) (h10 : Predicate2 x) (h11 : Predicate21 x) (h12 : Predicate23 x) (h13 : Predicate25 x) (h14 : Predicate28 x) (h15 : Predicate3 x) (h16 : Predicate5 x) (h17 : Predicate6 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate1 at h1
  unfold Predicate10 at h2
  unfold Predicate11 at h3
  unfold Predicate12 at h4
  unfold Predicate13 at h5
  unfold Predicate14 at h6
  unfold Predicate15 at h7
  unfold Predicate16 at h8
  unfold Predicate17 at h9
  unfold Predicate2 at h10
  unfold Predicate21 at h11
  unfold Predicate23 at h12
  unfold Predicate25 at h13
  unfold Predicate28 at h14
  unfold Predicate3 at h15
  unfold Predicate5 at h16
  unfold Predicate6 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem r3cut43 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate11 x) (h3 : Predicate12 x) (h4 : Predicate13 x) (h5 : Predicate14 x) (h6 : Predicate15 x) (h7 : Predicate16 x) (h8 : Predicate17 x) (h9 : Predicate2 x) (h10 : Predicate22 x) (h11 : Predicate23 x) (h12 : Predicate25 x) (h13 : Predicate28 x) (h14 : Predicate3 x) (h15 : Predicate31 x) (h16 : Predicate5 x) (h17 : Predicate6 x) (h18 : Predicate8 x) (h19 : Predicate9 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate1 at h1
  unfold Predicate11 at h2
  unfold Predicate12 at h3
  unfold Predicate13 at h4
  unfold Predicate14 at h5
  unfold Predicate15 at h6
  unfold Predicate16 at h7
  unfold Predicate17 at h8
  unfold Predicate2 at h9
  unfold Predicate22 at h10
  unfold Predicate23 at h11
  unfold Predicate25 at h12
  unfold Predicate28 at h13
  unfold Predicate3 at h14
  unfold Predicate31 at h15
  unfold Predicate5 at h16
  unfold Predicate6 at h17
  unfold Predicate8 at h18
  unfold Predicate9 at h19
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19]
private theorem r3cut44 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate11 x) (h3 : Predicate12 x) (h4 : Predicate14 x) (h5 : Predicate15 x) (h6 : Predicate17 x) (h7 : Predicate2 x) (h8 : Predicate24 x) (h9 : Predicate25 x) (h10 : Predicate28 x) (h11 : Predicate3 x) (h12 : Predicate31 x) (h13 : Predicate5 x) (h14 : Predicate6 x) (h15 : Predicate9 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate1 at h1
  unfold Predicate11 at h2
  unfold Predicate12 at h3
  unfold Predicate14 at h4
  unfold Predicate15 at h5
  unfold Predicate17 at h6
  unfold Predicate2 at h7
  unfold Predicate24 at h8
  unfold Predicate25 at h9
  unfold Predicate28 at h10
  unfold Predicate3 at h11
  unfold Predicate31 at h12
  unfold Predicate5 at h13
  unfold Predicate6 at h14
  unfold Predicate9 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem r3cut45 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate10 x) (h3 : Predicate11 x) (h4 : Predicate14 x) (h5 : Predicate15 x) (h6 : Predicate17 x) (h7 : Predicate19 x) (h8 : Predicate2 x) (h9 : Predicate20 x) (h10 : Predicate29 x) (h11 : Predicate3 x) (h12 : Predicate31 x) (h13 : Predicate5 x) (h14 : Predicate6 x) (h15 : Predicate9 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate1 at h1
  unfold Predicate10 at h2
  unfold Predicate11 at h3
  unfold Predicate14 at h4
  unfold Predicate15 at h5
  unfold Predicate17 at h6
  unfold Predicate19 at h7
  unfold Predicate2 at h8
  unfold Predicate20 at h9
  unfold Predicate29 at h10
  unfold Predicate3 at h11
  unfold Predicate31 at h12
  unfold Predicate5 at h13
  unfold Predicate6 at h14
  unfold Predicate9 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem r3cut46 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate10 x) (h3 : Predicate11 x) (h4 : Predicate14 x) (h5 : Predicate15 x) (h6 : Predicate17 x) (h7 : Predicate19 x) (h8 : Predicate2 x) (h9 : Predicate23 x) (h10 : Predicate29 x) (h11 : Predicate3 x) (h12 : Predicate31 x) (h13 : Predicate5 x) (h14 : Predicate6 x) (h15 : Predicate8 x) (h16 : Predicate9 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate1 at h1
  unfold Predicate10 at h2
  unfold Predicate11 at h3
  unfold Predicate14 at h4
  unfold Predicate15 at h5
  unfold Predicate17 at h6
  unfold Predicate19 at h7
  unfold Predicate2 at h8
  unfold Predicate23 at h9
  unfold Predicate29 at h10
  unfold Predicate3 at h11
  unfold Predicate31 at h12
  unfold Predicate5 at h13
  unfold Predicate6 at h14
  unfold Predicate8 at h15
  unfold Predicate9 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut47 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate10 x) (h3 : Predicate11 x) (h4 : Predicate14 x) (h5 : Predicate15 x) (h6 : Predicate17 x) (h7 : Predicate19 x) (h8 : Predicate2 x) (h9 : Predicate24 x) (h10 : Predicate29 x) (h11 : Predicate3 x) (h12 : Predicate31 x) (h13 : Predicate5 x) (h14 : Predicate6 x) (h15 : Predicate9 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate1 at h1
  unfold Predicate10 at h2
  unfold Predicate11 at h3
  unfold Predicate14 at h4
  unfold Predicate15 at h5
  unfold Predicate17 at h6
  unfold Predicate19 at h7
  unfold Predicate2 at h8
  unfold Predicate24 at h9
  unfold Predicate29 at h10
  unfold Predicate3 at h11
  unfold Predicate31 at h12
  unfold Predicate5 at h13
  unfold Predicate6 at h14
  unfold Predicate9 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem r3cut48 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate10 x) (h3 : Predicate11 x) (h4 : Predicate12 x) (h5 : Predicate14 x) (h6 : Predicate15 x) (h7 : Predicate17 x) (h8 : Predicate2 x) (h9 : Predicate20 x) (h10 : Predicate25 x) (h11 : Predicate29 x) (h12 : Predicate3 x) (h13 : Predicate31 x) (h14 : Predicate5 x) (h15 : Predicate6 x) (h16 : Predicate9 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate1 at h1
  unfold Predicate10 at h2
  unfold Predicate11 at h3
  unfold Predicate12 at h4
  unfold Predicate14 at h5
  unfold Predicate15 at h6
  unfold Predicate17 at h7
  unfold Predicate2 at h8
  unfold Predicate20 at h9
  unfold Predicate25 at h10
  unfold Predicate29 at h11
  unfold Predicate3 at h12
  unfold Predicate31 at h13
  unfold Predicate5 at h14
  unfold Predicate6 at h15
  unfold Predicate9 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut49 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate11 x) (h3 : Predicate12 x) (h4 : Predicate13 x) (h5 : Predicate14 x) (h6 : Predicate15 x) (h7 : Predicate16 x) (h8 : Predicate17 x) (h9 : Predicate2 x) (h10 : Predicate21 x) (h11 : Predicate23 x) (h12 : Predicate25 x) (h13 : Predicate29 x) (h14 : Predicate3 x) (h15 : Predicate31 x) (h16 : Predicate5 x) (h17 : Predicate6 x) (h18 : Predicate8 x) (h19 : Predicate9 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate1 at h1
  unfold Predicate11 at h2
  unfold Predicate12 at h3
  unfold Predicate13 at h4
  unfold Predicate14 at h5
  unfold Predicate15 at h6
  unfold Predicate16 at h7
  unfold Predicate17 at h8
  unfold Predicate2 at h9
  unfold Predicate21 at h10
  unfold Predicate23 at h11
  unfold Predicate25 at h12
  unfold Predicate29 at h13
  unfold Predicate3 at h14
  unfold Predicate31 at h15
  unfold Predicate5 at h16
  unfold Predicate6 at h17
  unfold Predicate8 at h18
  unfold Predicate9 at h19
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19]
private theorem r3cut50 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate11 x) (h3 : Predicate12 x) (h4 : Predicate13 x) (h5 : Predicate14 x) (h6 : Predicate15 x) (h7 : Predicate16 x) (h8 : Predicate17 x) (h9 : Predicate2 x) (h10 : Predicate22 x) (h11 : Predicate23 x) (h12 : Predicate25 x) (h13 : Predicate29 x) (h14 : Predicate3 x) (h15 : Predicate31 x) (h16 : Predicate5 x) (h17 : Predicate6 x) (h18 : Predicate8 x) (h19 : Predicate9 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate1 at h1
  unfold Predicate11 at h2
  unfold Predicate12 at h3
  unfold Predicate13 at h4
  unfold Predicate14 at h5
  unfold Predicate15 at h6
  unfold Predicate16 at h7
  unfold Predicate17 at h8
  unfold Predicate2 at h9
  unfold Predicate22 at h10
  unfold Predicate23 at h11
  unfold Predicate25 at h12
  unfold Predicate29 at h13
  unfold Predicate3 at h14
  unfold Predicate31 at h15
  unfold Predicate5 at h16
  unfold Predicate6 at h17
  unfold Predicate8 at h18
  unfold Predicate9 at h19
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19]
private theorem r3cut51 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate11 x) (h3 : Predicate12 x) (h4 : Predicate14 x) (h5 : Predicate15 x) (h6 : Predicate17 x) (h7 : Predicate2 x) (h8 : Predicate24 x) (h9 : Predicate25 x) (h10 : Predicate29 x) (h11 : Predicate3 x) (h12 : Predicate31 x) (h13 : Predicate5 x) (h14 : Predicate6 x) (h15 : Predicate9 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate1 at h1
  unfold Predicate11 at h2
  unfold Predicate12 at h3
  unfold Predicate14 at h4
  unfold Predicate15 at h5
  unfold Predicate17 at h6
  unfold Predicate2 at h7
  unfold Predicate24 at h8
  unfold Predicate25 at h9
  unfold Predicate29 at h10
  unfold Predicate3 at h11
  unfold Predicate31 at h12
  unfold Predicate5 at h13
  unfold Predicate6 at h14
  unfold Predicate9 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem r3cut52 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate10 x) (h3 : Predicate11 x) (h4 : Predicate14 x) (h5 : Predicate15 x) (h6 : Predicate17 x) (h7 : Predicate19 x) (h8 : Predicate2 x) (h9 : Predicate20 x) (h10 : Predicate3 x) (h11 : Predicate30 x) (h12 : Predicate31 x) (h13 : Predicate5 x) (h14 : Predicate6 x) (h15 : Predicate9 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate1 at h1
  unfold Predicate10 at h2
  unfold Predicate11 at h3
  unfold Predicate14 at h4
  unfold Predicate15 at h5
  unfold Predicate17 at h6
  unfold Predicate19 at h7
  unfold Predicate2 at h8
  unfold Predicate20 at h9
  unfold Predicate3 at h10
  unfold Predicate30 at h11
  unfold Predicate31 at h12
  unfold Predicate5 at h13
  unfold Predicate6 at h14
  unfold Predicate9 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem r3cut53 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate10 x) (h3 : Predicate11 x) (h4 : Predicate14 x) (h5 : Predicate15 x) (h6 : Predicate17 x) (h7 : Predicate19 x) (h8 : Predicate2 x) (h9 : Predicate23 x) (h10 : Predicate3 x) (h11 : Predicate30 x) (h12 : Predicate31 x) (h13 : Predicate5 x) (h14 : Predicate6 x) (h15 : Predicate8 x) (h16 : Predicate9 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate1 at h1
  unfold Predicate10 at h2
  unfold Predicate11 at h3
  unfold Predicate14 at h4
  unfold Predicate15 at h5
  unfold Predicate17 at h6
  unfold Predicate19 at h7
  unfold Predicate2 at h8
  unfold Predicate23 at h9
  unfold Predicate3 at h10
  unfold Predicate30 at h11
  unfold Predicate31 at h12
  unfold Predicate5 at h13
  unfold Predicate6 at h14
  unfold Predicate8 at h15
  unfold Predicate9 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut54 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate10 x) (h3 : Predicate11 x) (h4 : Predicate14 x) (h5 : Predicate15 x) (h6 : Predicate17 x) (h7 : Predicate19 x) (h8 : Predicate2 x) (h9 : Predicate24 x) (h10 : Predicate3 x) (h11 : Predicate30 x) (h12 : Predicate31 x) (h13 : Predicate5 x) (h14 : Predicate6 x) (h15 : Predicate9 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate1 at h1
  unfold Predicate10 at h2
  unfold Predicate11 at h3
  unfold Predicate14 at h4
  unfold Predicate15 at h5
  unfold Predicate17 at h6
  unfold Predicate19 at h7
  unfold Predicate2 at h8
  unfold Predicate24 at h9
  unfold Predicate3 at h10
  unfold Predicate30 at h11
  unfold Predicate31 at h12
  unfold Predicate5 at h13
  unfold Predicate6 at h14
  unfold Predicate9 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
private theorem r3cut55 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate10 x) (h3 : Predicate11 x) (h4 : Predicate12 x) (h5 : Predicate14 x) (h6 : Predicate15 x) (h7 : Predicate17 x) (h8 : Predicate2 x) (h9 : Predicate20 x) (h10 : Predicate25 x) (h11 : Predicate3 x) (h12 : Predicate30 x) (h13 : Predicate31 x) (h14 : Predicate5 x) (h15 : Predicate6 x) (h16 : Predicate9 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate1 at h1
  unfold Predicate10 at h2
  unfold Predicate11 at h3
  unfold Predicate12 at h4
  unfold Predicate14 at h5
  unfold Predicate15 at h6
  unfold Predicate17 at h7
  unfold Predicate2 at h8
  unfold Predicate20 at h9
  unfold Predicate25 at h10
  unfold Predicate3 at h11
  unfold Predicate30 at h12
  unfold Predicate31 at h13
  unfold Predicate5 at h14
  unfold Predicate6 at h15
  unfold Predicate9 at h16
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
private theorem r3cut56 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate10 x) (h3 : Predicate11 x) (h4 : Predicate12 x) (h5 : Predicate13 x) (h6 : Predicate14 x) (h7 : Predicate15 x) (h8 : Predicate16 x) (h9 : Predicate17 x) (h10 : Predicate2 x) (h11 : Predicate21 x) (h12 : Predicate23 x) (h13 : Predicate25 x) (h14 : Predicate3 x) (h15 : Predicate30 x) (h16 : Predicate5 x) (h17 : Predicate6 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate1 at h1
  unfold Predicate10 at h2
  unfold Predicate11 at h3
  unfold Predicate12 at h4
  unfold Predicate13 at h5
  unfold Predicate14 at h6
  unfold Predicate15 at h7
  unfold Predicate16 at h8
  unfold Predicate17 at h9
  unfold Predicate2 at h10
  unfold Predicate21 at h11
  unfold Predicate23 at h12
  unfold Predicate25 at h13
  unfold Predicate3 at h14
  unfold Predicate30 at h15
  unfold Predicate5 at h16
  unfold Predicate6 at h17
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
private theorem r3cut57 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate11 x) (h3 : Predicate12 x) (h4 : Predicate13 x) (h5 : Predicate14 x) (h6 : Predicate15 x) (h7 : Predicate16 x) (h8 : Predicate17 x) (h9 : Predicate2 x) (h10 : Predicate22 x) (h11 : Predicate23 x) (h12 : Predicate25 x) (h13 : Predicate3 x) (h14 : Predicate30 x) (h15 : Predicate31 x) (h16 : Predicate5 x) (h17 : Predicate6 x) (h18 : Predicate8 x) (h19 : Predicate9 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate1 at h1
  unfold Predicate11 at h2
  unfold Predicate12 at h3
  unfold Predicate13 at h4
  unfold Predicate14 at h5
  unfold Predicate15 at h6
  unfold Predicate16 at h7
  unfold Predicate17 at h8
  unfold Predicate2 at h9
  unfold Predicate22 at h10
  unfold Predicate23 at h11
  unfold Predicate25 at h12
  unfold Predicate3 at h13
  unfold Predicate30 at h14
  unfold Predicate31 at h15
  unfold Predicate5 at h16
  unfold Predicate6 at h17
  unfold Predicate8 at h18
  unfold Predicate9 at h19
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19]
private theorem r3cut58 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate11 x) (h3 : Predicate12 x) (h4 : Predicate14 x) (h5 : Predicate15 x) (h6 : Predicate17 x) (h7 : Predicate2 x) (h8 : Predicate24 x) (h9 : Predicate25 x) (h10 : Predicate3 x) (h11 : Predicate30 x) (h12 : Predicate31 x) (h13 : Predicate5 x) (h14 : Predicate6 x) (h15 : Predicate9 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate1 at h1
  unfold Predicate11 at h2
  unfold Predicate12 at h3
  unfold Predicate14 at h4
  unfold Predicate15 at h5
  unfold Predicate17 at h6
  unfold Predicate2 at h7
  unfold Predicate24 at h8
  unfold Predicate25 at h9
  unfold Predicate3 at h10
  unfold Predicate30 at h11
  unfold Predicate31 at h12
  unfold Predicate5 at h13
  unfold Predicate6 at h14
  unfold Predicate9 at h15
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
theorem exclude_rows (x : ℕ → ℚ) (_hx : x 0=1) (source : NativeRows x)
    (rows0 : PriceFailure x) (rows1 : CompanionUpper x) (rows2 : FourthUpper x) (rows3 : FirstPlaneUpper x)
    (rows4 : PolarUpper x) (hdy : Predicate34 x) (hdz : Predicate35 x) (hpole : Predicate36 x) (extraTotal : TotalFailure x) : False := by
  rcases rows0 with a0|a0|a0|a0|a0|a0
  · rcases rows1 with a1|a1
    · rcases rows2 with a2|a2|a2
      · exact r3cut0 x source.row10 source.row11 source.row14 source.row15 source.row17 a0 a1 source.row2 a2 source.row31 source.row4 source.row6 source.row7 source.row9
      · exact r3cut1 x source.row10 source.row11 source.row14 source.row15 source.row17 a0 a1 source.row2 a2 source.row31 source.row4 source.row6 source.row7 source.row8 source.row9
      · exact r3cut2 x source.row10 source.row11 source.row14 source.row15 source.row17 a0 a1 source.row2 a2 source.row31 source.row4 source.row6 source.row7 source.row9
    · rcases rows2 with a2|a2|a2
      · exact r3cut3 x source.row10 source.row11 source.row12 source.row14 source.row15 source.row17 a0 source.row2 a2 a1 source.row31 source.row4 source.row6 source.row7 source.row9
      · rcases rows3 with a3|a3
        · rcases rows4 with a4|a4
          · exact r3cut4 x source.row11 source.row12 source.row14 source.row15 source.row17 a0 source.row2 a2 a1 source.row31 a4 source.row4 source.row6 source.row7 source.row8 source.row9
          · rcases extraTotal with a5|a5|a5|a5|a5|a5
            · exact r3cut5 x source.row11 source.row12 source.row14 source.row15 source.row17 source.row2 a2 a1 source.row31 hdz hpole source.row4 source.row6 source.row7 source.row8 source.row9 a5
            · exact r3cut6 x source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 source.row2 a3 a2 a1 a4 source.row4 source.row5 source.row6 source.row7 source.row8 a5
            · exact r3cut7 x source.row0 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 a0 source.row2 a3 a2 a1 a4 source.row4 source.row5 source.row6 source.row8 a5
            · exact r3cut8 x source.row0 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 a0 source.row2 a3 a2 a1 source.row31 source.row4 source.row5 source.row6 source.row8 source.row9 a5
            · exact r3cut9 x source.row0 source.row11 source.row12 source.row13 source.row14 source.row15 source.row17 a0 source.row2 a3 a2 a1 a4 hdz hpole source.row4 source.row5 source.row6 source.row8 a5
            · exact r3cut10 x source.row0 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 a0 source.row2 a3 a2 a1 a4 source.row4 source.row5 source.row6 source.row8 a5
        · rcases rows4 with a4|a4
          · exact r3cut4 x source.row11 source.row12 source.row14 source.row15 source.row17 a0 source.row2 a2 a1 source.row31 a4 source.row4 source.row6 source.row7 source.row8 source.row9
          · rcases extraTotal with a5|a5|a5|a5|a5|a5
            · exact r3cut5 x source.row11 source.row12 source.row14 source.row15 source.row17 source.row2 a2 a1 source.row31 hdz hpole source.row4 source.row6 source.row7 source.row8 source.row9 a5
            · exact r3cut11 x source.row11 source.row12 source.row14 source.row15 source.row17 source.row2 a2 a1 source.row31 hdz hpole source.row4 source.row5 source.row6 source.row7 source.row8 source.row9 a5
            · exact r3cut12 x source.row0 source.row11 source.row12 source.row13 source.row14 source.row15 source.row17 a0 source.row2 a3 a2 a1 a4 hdz hpole source.row4 source.row5 source.row6 source.row8 source.row9 a5
            · exact r3cut13 x source.row0 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 a0 source.row2 a3 a2 a1 a4 source.row4 source.row5 source.row6 source.row8 source.row9 a5
            · exact r3cut14 x source.row0 source.row11 source.row12 source.row13 source.row14 source.row15 source.row17 a0 source.row2 a3 a2 a1 a4 hdz hpole source.row4 source.row5 source.row6 source.row8 source.row9 a5
            · exact r3cut15 x source.row0 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 a0 source.row2 a3 a2 a1 a4 source.row4 source.row5 source.row6 source.row8 source.row9 a5
      · exact r3cut16 x source.row11 source.row12 source.row14 source.row15 source.row17 a0 source.row2 a2 a1 source.row31 source.row4 source.row6 source.row7 source.row9
  · rcases rows1 with a1|a1
    · rcases rows2 with a2|a2|a2
      · exact r3cut17 x source.row10 source.row11 source.row14 source.row15 source.row17 a1 source.row2 a2 a0 source.row31 source.row4 source.row5 source.row6 source.row7 source.row9
      · exact r3cut18 x source.row10 source.row11 source.row14 source.row15 source.row17 a1 source.row2 a2 a0 source.row31 source.row4 source.row5 source.row6 source.row7 source.row8 source.row9
      · exact r3cut19 x source.row10 source.row11 source.row14 source.row15 source.row17 a1 source.row2 a2 a0 source.row31 source.row4 source.row5 source.row6 source.row7 source.row9
    · rcases rows2 with a2|a2|a2
      · exact r3cut20 x source.row10 source.row11 source.row12 source.row14 source.row15 source.row17 source.row2 a2 a1 a0 source.row31 source.row4 source.row5 source.row6 source.row7 source.row9
      · rcases rows3 with a3|a3
        · rcases rows4 with a4|a4
          · exact r3cut21 x source.row11 source.row12 source.row14 source.row15 source.row17 source.row2 a2 a1 a0 source.row31 a4 source.row4 source.row5 source.row6 source.row7 source.row8 source.row9
          · rcases extraTotal with a5|a5|a5|a5|a5|a5
            · exact r3cut5 x source.row11 source.row12 source.row14 source.row15 source.row17 source.row2 a2 a1 source.row31 hdz hpole source.row4 source.row6 source.row7 source.row8 source.row9 a5
            · exact r3cut6 x source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 source.row2 a3 a2 a1 a4 source.row4 source.row5 source.row6 source.row7 source.row8 a5
            · exact r3cut22 x source.row0 source.row1 source.row10 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 source.row2 a3 a2 a1 source.row3 source.row5 source.row6 a5
            · exact r3cut23 x source.row0 source.row11 source.row12 source.row13 source.row14 source.row15 source.row17 source.row2 a3 a2 a1 a0 a4 hdz hpole source.row4 source.row5 source.row6 source.row8 a5
            · exact r3cut24 x source.row0 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 source.row2 a3 a2 a1 a0 a4 source.row4 source.row5 source.row6 source.row8 a5
            · exact r3cut25 x source.row0 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 source.row2 a3 a2 a1 a0 a4 source.row4 source.row5 source.row6 source.row8 a5
        · rcases rows4 with a4|a4
          · exact r3cut21 x source.row11 source.row12 source.row14 source.row15 source.row17 source.row2 a2 a1 a0 source.row31 a4 source.row4 source.row5 source.row6 source.row7 source.row8 source.row9
          · rcases extraTotal with a5|a5|a5|a5|a5|a5
            · exact r3cut5 x source.row11 source.row12 source.row14 source.row15 source.row17 source.row2 a2 a1 source.row31 hdz hpole source.row4 source.row6 source.row7 source.row8 source.row9 a5
            · exact r3cut11 x source.row11 source.row12 source.row14 source.row15 source.row17 source.row2 a2 a1 source.row31 hdz hpole source.row4 source.row5 source.row6 source.row7 source.row8 source.row9 a5
            · exact r3cut26 x source.row0 source.row11 source.row12 source.row13 source.row14 source.row15 source.row17 source.row2 a3 a2 a1 a0 a4 hdz hpole source.row4 source.row5 source.row6 source.row8 source.row9 a5
            · exact r3cut27 x source.row0 source.row10 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 source.row2 a3 a2 a1 a0 source.row4 source.row5 source.row6 source.row9 a5
            · exact r3cut28 x source.row0 source.row11 source.row12 source.row13 source.row14 source.row15 source.row17 source.row2 a3 a2 a1 a0 a4 hdz hpole source.row4 source.row5 source.row6 source.row8 source.row9 a5
            · exact r3cut29 x source.row0 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 source.row2 a3 a2 a1 a0 a4 source.row4 source.row5 source.row6 source.row8 source.row9 a5
      · exact r3cut30 x source.row11 source.row12 source.row14 source.row15 source.row17 source.row2 a2 a1 a0 source.row31 source.row4 source.row5 source.row6 source.row7 source.row9
  · rcases rows1 with a1|a1
    · rcases rows2 with a2|a2|a2
      · exact r3cut31 x source.row0 source.row1 source.row10 source.row11 source.row14 source.row15 source.row17 a1 source.row2 a2 a0 source.row3 source.row31 source.row5 source.row6 source.row9
      · exact r3cut32 x source.row0 source.row1 source.row10 source.row11 source.row14 source.row15 source.row17 a1 source.row2 a2 a0 source.row3 source.row31 source.row5 source.row6 source.row8 source.row9
      · exact r3cut33 x source.row0 source.row1 source.row10 source.row11 source.row14 source.row15 source.row17 a1 source.row2 a2 a0 source.row3 source.row31 source.row5 source.row6 source.row9
    · rcases rows2 with a2|a2|a2
      · exact r3cut34 x source.row0 source.row1 source.row10 source.row11 source.row12 source.row14 source.row15 source.row17 source.row2 a2 a1 a0 source.row3 source.row31 source.row5 source.row6 source.row9
      · rcases rows3 with a3|a3
        · exact r3cut35 x source.row0 source.row1 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 source.row2 a3 a2 a1 a0 source.row3 source.row31 source.row5 source.row6 source.row8 source.row9
        · exact r3cut36 x source.row0 source.row1 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 source.row2 a3 a2 a1 a0 source.row3 source.row31 source.row5 source.row6 source.row8 source.row9
      · exact r3cut37 x source.row0 source.row1 source.row11 source.row12 source.row14 source.row15 source.row17 source.row2 a2 a1 a0 source.row3 source.row31 source.row5 source.row6 source.row9
  · rcases rows1 with a1|a1
    · rcases rows2 with a2|a2|a2
      · exact r3cut38 x source.row0 source.row1 source.row10 source.row11 source.row14 source.row15 source.row17 a1 source.row2 a2 a0 source.row3 source.row31 source.row5 source.row6 source.row9
      · exact r3cut39 x source.row0 source.row1 source.row10 source.row11 source.row14 source.row15 source.row17 a1 source.row2 a2 a0 source.row3 source.row31 source.row5 source.row6 source.row8 source.row9
      · exact r3cut40 x source.row0 source.row1 source.row10 source.row11 source.row14 source.row15 source.row17 a1 source.row2 a2 a0 source.row3 source.row31 source.row5 source.row6 source.row9
    · rcases rows2 with a2|a2|a2
      · exact r3cut41 x source.row0 source.row1 source.row10 source.row11 source.row12 source.row14 source.row15 source.row17 source.row2 a2 a1 a0 source.row3 source.row31 source.row5 source.row6 source.row9
      · rcases rows3 with a3|a3
        · exact r3cut42 x source.row0 source.row1 source.row10 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 source.row2 a3 a2 a1 a0 source.row3 source.row5 source.row6
        · exact r3cut43 x source.row0 source.row1 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 source.row2 a3 a2 a1 a0 source.row3 source.row31 source.row5 source.row6 source.row8 source.row9
      · exact r3cut44 x source.row0 source.row1 source.row11 source.row12 source.row14 source.row15 source.row17 source.row2 a2 a1 a0 source.row3 source.row31 source.row5 source.row6 source.row9
  · rcases rows1 with a1|a1
    · rcases rows2 with a2|a2|a2
      · exact r3cut45 x source.row0 source.row1 source.row10 source.row11 source.row14 source.row15 source.row17 a1 source.row2 a2 a0 source.row3 source.row31 source.row5 source.row6 source.row9
      · exact r3cut46 x source.row0 source.row1 source.row10 source.row11 source.row14 source.row15 source.row17 a1 source.row2 a2 a0 source.row3 source.row31 source.row5 source.row6 source.row8 source.row9
      · exact r3cut47 x source.row0 source.row1 source.row10 source.row11 source.row14 source.row15 source.row17 a1 source.row2 a2 a0 source.row3 source.row31 source.row5 source.row6 source.row9
    · rcases rows2 with a2|a2|a2
      · exact r3cut48 x source.row0 source.row1 source.row10 source.row11 source.row12 source.row14 source.row15 source.row17 source.row2 a2 a1 a0 source.row3 source.row31 source.row5 source.row6 source.row9
      · rcases rows3 with a3|a3
        · exact r3cut49 x source.row0 source.row1 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 source.row2 a3 a2 a1 a0 source.row3 source.row31 source.row5 source.row6 source.row8 source.row9
        · exact r3cut50 x source.row0 source.row1 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 source.row2 a3 a2 a1 a0 source.row3 source.row31 source.row5 source.row6 source.row8 source.row9
      · exact r3cut51 x source.row0 source.row1 source.row11 source.row12 source.row14 source.row15 source.row17 source.row2 a2 a1 a0 source.row3 source.row31 source.row5 source.row6 source.row9
  · rcases rows1 with a1|a1
    · rcases rows2 with a2|a2|a2
      · exact r3cut52 x source.row0 source.row1 source.row10 source.row11 source.row14 source.row15 source.row17 a1 source.row2 a2 source.row3 a0 source.row31 source.row5 source.row6 source.row9
      · exact r3cut53 x source.row0 source.row1 source.row10 source.row11 source.row14 source.row15 source.row17 a1 source.row2 a2 source.row3 a0 source.row31 source.row5 source.row6 source.row8 source.row9
      · exact r3cut54 x source.row0 source.row1 source.row10 source.row11 source.row14 source.row15 source.row17 a1 source.row2 a2 source.row3 a0 source.row31 source.row5 source.row6 source.row9
    · rcases rows2 with a2|a2|a2
      · exact r3cut55 x source.row0 source.row1 source.row10 source.row11 source.row12 source.row14 source.row15 source.row17 source.row2 a2 a1 source.row3 a0 source.row31 source.row5 source.row6 source.row9
      · rcases rows3 with a3|a3
        · exact r3cut56 x source.row0 source.row1 source.row10 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 source.row2 a3 a2 a1 source.row3 a0 source.row5 source.row6
        · exact r3cut57 x source.row0 source.row1 source.row11 source.row12 source.row13 source.row14 source.row15 source.row16 source.row17 source.row2 a3 a2 a1 source.row3 a0 source.row31 source.row5 source.row6 source.row8 source.row9
      · exact r3cut58 x source.row0 source.row1 source.row11 source.row12 source.row14 source.row15 source.row17 source.row2 a2 a1 source.row3 a0 source.row31 source.row5 source.row6 source.row9

private theorem lift_nonneg_price_failure_extended {a : ℤ} (h : (0:ℚ)≤a) : 0≤a := by exact_mod_cast h
theorem price_failure_extended {x : ℕ→ℚ} {wf n₀ n₁ n₃ e : ℤ}
    (w : x 2=wf) (a : x 4=n₀) (b : x 5=n₁) (c : x 6=n₃) (d : x 7=e)
    (no : ¬B6412JointH16Total.EncodedPass wf n₀ n₁ n₃ e) : PriceFailure x := by
  by_contra h
  apply no
  unfold PriceFailure at h
  push_neg at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  unfold Predicate18 at h₁; unfold Predicate26 at h₂; unfold Predicate27 at h₃; unfold Predicate28 at h₄; unfold Predicate29 at h₅; unfold Predicate30 at h₆
  rw [a,b,c,d] at h₁
  rw [w,a,b,c,d] at h₂ h₃ h₄ h₅ h₆
  refine ⟨?_,?_,?_⟩
  · apply lift_nonneg_price_failure_extended; push_cast; linarith only [h₁]
  · apply lift_nonneg_price_failure_extended; push_cast; linarith only [h₂]
  · intro q hq upper
    apply (Int.cast_pos (R := ℚ)).mp
    rcases hq with rfl|rfl <;> cases upper <;> norm_num [B6412JointH16Total.encodedMargin] <;> push_cast <;>
      linarith only [h₃,h₄,h₅,h₆]
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.alphaNonzeroCrossJoint6412
