import ProximityPrize.SubmissionBinaryLower.H16ExtendedFailure6412
import ProximityPrize.SubmissionBinaryLower.BetaKernelFlatWronskianRows
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 3200000
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.alphaNonzeroCross6412
def Predicate0 (x : ℕ → ℚ) : Prop := ((x 4) ≥ (0 : ℚ))
def Predicate1 (x : ℕ → ℚ) : Prop := ((x 5) ≥ (0 : ℚ))
def Predicate2 (x : ℕ → ℚ) : Prop := ((x 6) ≥ (0 : ℚ))
def Predicate3 (x : ℕ → ℚ) : Prop := ((x 7) ≥ (0 : ℚ))
def Predicate4 (x : ℕ → ℚ) : Prop := (((x 7) + ((3 : ℚ) * (x 6))) ≤ (75001 : ℚ))
def Predicate5 (x : ℕ → ℚ) : Prop := ((x 2) = ((x 1) + (5242874 : ℚ)))
def Predicate6 (x : ℕ → ℚ) : Prop := ((x 3) = ((x 4) + (x 5)))
def Predicate7 (x : ℕ → ℚ) : Prop := (((x 1) + ((2 : ℚ) * (x 3))) < (423870 : ℚ))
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
def Predicate18 (x : ℕ → ℚ) : Prop := ((((((185925619 : ℚ) + ((-(560 : ℚ)) * (x 4))) + ((-(560 : ℚ)) * (x 5))) + ((9520 : ℚ) * (x 6))) + ((-(560 : ℚ)) * (x 7))) < (0 : ℚ))
def Predicate19 (x : ℕ → ℚ) : Prop := ((x 11) ≤ ((x 13) + (x 1) + (-4 : ℚ)))
def Predicate20 (x : ℕ → ℚ) : Prop := (((4 : ℚ) * (x 21)) ≤ ((x 1) - (x 8) - (4 : ℚ)))
def Predicate21 (x : ℕ → ℚ) : Prop := (((x 19) + (x 14)) ≤ ((x 16) + ((x 1) / (2 : ℚ)) + (-2 : ℚ)))
def Predicate22 (x : ℕ → ℚ) : Prop := (((x 19) + (x 14)) ≤ ((x 16) + ((((x 9) + (x 1)) - (x 13)) / (2 : ℚ)) + (-((x 12) / (4 : ℚ))) + (-((7 : ℚ) / (4 : ℚ)))))
def Predicate23 (x : ℕ → ℚ) : Prop := (((4 : ℚ) * (x 21)) ≤ (((4 : ℚ) * (x 12)) - (4 : ℚ)))
def Predicate24 (x : ℕ → ℚ) : Prop := (((4 : ℚ) * (x 21)) ≤ ((x 9) + (-(x 8)) + ((2 : ℚ) * (x 12)) + (-2 : ℚ)))
def Predicate25 (x : ℕ → ℚ) : Prop := ((x 11) ≤ (((2 : ℚ) * (x 13)) + ((2 : ℚ) * (x 12)) + (-2 : ℚ)))
def Predicate26 (x : ℕ → ℚ) : Prop := (((((((191168494 : ℚ) + ((-(1 : ℚ)) * (x 2))) + ((-(560 : ℚ)) * (x 4))) + ((-(560 : ℚ)) * (x 5))) + ((9520 : ℚ) * (x 6))) + ((-(560 : ℚ)) * (x 7))) < (0 : ℚ))
def Predicate27 (x : ℕ → ℚ) : Prop := (((((((-(756988618099904424950962 : ℚ)) + ((137056647540154148 : ℚ) * (x 2))) + ((369791166058648756 : ℚ) * (x 4))) + ((184888689119257356 : ℚ) * (x 5))) + ((-(156934418254173036 : ℚ)) * (x 6))) + ((490009488360 : ℚ) * (x 7))) ≤ (0 : ℚ))
def Predicate28 (x : ℕ → ℚ) : Prop := (((((((-(756980103973847177889198 : ℚ)) + ((137056631254191796 : ℚ) * (x 2))) + ((369792120300762274 : ℚ) * (x 4))) + ((184889665332527074 : ℚ) * (x 5))) + ((-(156901497005164152 : ℚ)) * (x 6))) + ((1488192217680 : ℚ) * (x 7))) ≤ (0 : ℚ))
def Predicate29 (x : ℕ → ℚ) : Prop := (((((((-(1513977235309220583174370 : ℚ)) + ((274113294919061144 : ℚ) * (x 2))) + ((739582331682241910 : ℚ) * (x 4))) + ((369777378020995310 : ℚ) * (x 5))) + ((-(313868836323714348 : ℚ)) * (x 6))) + ((980018976720 : ℚ) * (x 7))) ≤ (0 : ℚ))
def Predicate30 (x : ℕ → ℚ) : Prop := (((((((-(1513960207057106089050842 : ℚ)) + ((274113262347136440 : ℚ) * (x 2))) + ((739584240166468946 : ℚ) * (x 4))) + ((369779330447534746 : ℚ) * (x 5))) + ((-(313802993825696580 : ℚ)) * (x 6))) + ((2976384435360 : ℚ) * (x 7))) ≤ (0 : ℚ))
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
  refine ⟨(Int.cast_le (R:=ℚ)).mp (by push_cast; linarith only [h₁]),
    (Int.cast_le (R:=ℚ)).mp (by push_cast; linarith only [h₂]), fun qp hqp upper => ?_⟩
  rcases hqp with rfl|rfl <;> cases upper <;>
    exact (Int.cast_lt (R:=ℚ)).mp (by push_cast; norm_num [B6412H16Total.encodedMargin]; linarith only [h₃,h₄,h₅,h₆])
theorem exclude_rows (x : ℕ → ℚ) (_hx : x 0=1) (source : NativeRows x)
    (rows0 : PriceFailure x) (rows1 : CompanionUpper x) (rows2 : FourthUpper x) (rows3 : FirstPlaneUpper x)
    (rows4 : PolarUpper x) (hdy : Predicate34 x) (hdz : Predicate35 x) (hpole : Predicate36 x) (haux : Predicate37 x)
    (_htot : flatWronskian.PriceFailure x) : False := by
  have h0 := source.row0; have h1 := source.row1; have h2 := source.row2; have h3 := source.row3
  have h4 := source.row4; have h5 := source.row5; have h6 := source.row6; have h7 := source.row7
  have h8 := source.row8; have h9 := source.row9; have h10 := source.row10; have h11 := source.row11
  have h12 := source.row12; have h13 := source.row13; have h14 := source.row14; have h15 := source.row15
  have h16 := source.row16; have h17 := source.row17; have h31 := source.row31
  unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate3 at h3
  unfold Predicate4 at h4; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate7 at h7
  unfold Predicate8 at h8; unfold Predicate9 at h9; unfold Predicate10 at h10; unfold Predicate11 at h11
  unfold Predicate12 at h12; unfold Predicate13 at h13; unfold Predicate14 at h14; unfold Predicate15 at h15
  unfold Predicate16 at h16; unfold Predicate17 at h17; unfold Predicate31 at h31
  unfold Predicate34 at hdy; unfold Predicate35 at hdz; unfold Predicate36 at hpole; unfold Predicate37 at haux
  unfold CompanionUpper Predicate19 Predicate25 at rows1
  unfold FourthUpper Predicate20 Predicate23 Predicate24 at rows2
  unfold FirstPlaneUpper Predicate21 Predicate22 at rows3
  unfold PolarUpper Predicate32 Predicate33 at rows4
  rcases rows0 with p|p|p|p|p|p
  · unfold Predicate18 at p; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,haux,p]
  · unfold Predicate26 at p; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,haux,p]
  · unfold Predicate27 at p
    rcases rows1 with c|c <;> rcases rows2 with u|u|u <;> rcases rows3 with v|v <;> rcases rows4 with w|w <;>
      linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h31,hdy,hdz,hpole,haux,c,u,v,w,p]
  · unfold Predicate28 at p
    rcases rows1 with c|c <;> rcases rows2 with u|u|u <;> rcases rows3 with v|v <;> rcases rows4 with w|w <;>
      linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h31,hdy,hdz,hpole,haux,c,u,v,w,p]
  · unfold Predicate29 at p
    rcases rows1 with c|c <;> rcases rows2 with u|u|u <;> rcases rows3 with v|v <;> rcases rows4 with w|w <;>
      linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h31,hdy,hdz,hpole,haux,c,u,v,w,p]
  · unfold Predicate30 at p
    rcases rows1 with c|c <;> rcases rows2 with u|u|u <;> rcases rows3 with v|v <;> rcases rows4 with w|w <;>
      linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h31,hdy,hdz,hpole,haux,c,u,v,w,p]
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.alphaNonzeroCross6412
