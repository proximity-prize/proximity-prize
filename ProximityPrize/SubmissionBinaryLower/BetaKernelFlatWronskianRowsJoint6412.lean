import ProximityPrize.SubmissionBinaryLower.H16JointFailure6412
import ProximityPrize.SubmissionBinaryLower.BetaKernelFlatWronskianRows
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 2600000
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.flatWronskianJoint6412
def Predicate0 (x : ℕ → ℚ) : Prop := ((x 4) ≥ (0 : ℚ))
def Predicate1 (x : ℕ → ℚ) : Prop := ((x 6) ≥ (0 : ℚ))
def Predicate2 (x : ℕ → ℚ) : Prop := ((x 7) ≥ (0 : ℚ))
def Predicate3 (x : ℕ → ℚ) : Prop := (((x 7) + ((3 : ℚ) * (x 6))) ≤ (75001 : ℚ))
def Predicate4 (x : ℕ → ℚ) : Prop := ((x 2) = ((x 1) + (5242874 : ℚ)))
def Predicate5 (x : ℕ → ℚ) : Prop := ((x 3) = ((x 4) + (x 5)))
def Predicate6 (x : ℕ → ℚ) : Prop := (((x 1) + ((2 : ℚ) * (x 3))) < (423870 : ℚ))
def Predicate7 (x : ℕ → ℚ) : Prop := ((x 10) ≥ (0 : ℚ))
def Predicate8 (x : ℕ → ℚ) : Prop := ((x 11) ≥ (0 : ℚ))
def Predicate9 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 11)) + (x 10) + (3 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
def Predicate10 (x : ℕ → ℚ) : Prop := (((x 8) + (x 10) + (5 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
def Predicate11 (x : ℕ → ℚ) : Prop := ((0 : ℚ) ≤ (x 5))
def Predicate12 (x : ℕ → ℚ) : Prop := (((2097152 : ℚ) + (x 11) + ((2 : ℚ) * (x 6))) ≤ (((2 : ℚ) * (x 9)) + ((2 : ℚ) * (x 8)) + ((8 : ℚ) * (x 3))))
def Predicate13 (x : ℕ → ℚ) : Prop := ((((((119597141 : ℚ) + ((-(530 : ℚ)) * (x 4))) + ((-(530 : ℚ)) * (x 5))) + ((8670 : ℚ) * (x 6))) + ((-(530 : ℚ)) * (x 7))) < (0 : ℚ))
def Predicate14 (x : ℕ → ℚ) : Prop := ((x 9) ≤ ((x 11) + (x 1) + (-4 : ℚ)))
def Predicate15 (x : ℕ → ℚ) : Prop := 2097158+16*x 6-2*x 1+4*x 11-4*x 8-12*x 3≤x 8
def Predicate16 (x : ℕ → ℚ) : Prop := 2097158+16*x 6-2*x 1+4*x 11-4*x 8-12*x 3≤x 9
def Predicate17 (x : ℕ → ℚ) : Prop := ((x 9) ≤ (((2 : ℚ) * (x 11)) + ((2 : ℚ) * (x 10)) + (-2 : ℚ)))
def Predicate18 (x : ℕ → ℚ) : Prop := (((((((124840016 : ℚ) + ((-(1 : ℚ)) * (x 2))) + ((-(530 : ℚ)) * (x 4))) + ((-(530 : ℚ)) * (x 5))) + ((8670 : ℚ) * (x 6))) + ((-(530 : ℚ)) * (x 7))) < (0 : ℚ))
def Predicate19 (x : ℕ → ℚ) : Prop := (((((((-(487715077428168532287908 : ℚ)) + ((88304223979118428 : ℚ) * (x 2))) + ((238496627449020328 : ℚ) * (x 4))) + ((119243812969004420 : ℚ) * (x 5))) + ((-(97679404261460316 : ℚ)) * (x 6))) + ((420835390140 : ℚ) * (x 7))) ≤ (0 : ℚ))
def Predicate20 (x : ℕ → ℚ) : Prop := (((((((-(487708102580911463937404 : ℚ)) + ((88304209593596821 : ℚ) * (x 2))) + ((238497361990033830 : ℚ) * (x 4))) + ((119244566937144510 : ℚ) * (x 5))) + ((-(97651852053555444 : ℚ)) * (x 6))) + ((1194229121820 : ℚ) * (x 7))) ≤ (0 : ℚ))
def Predicate21 (x : ℕ → ℚ) : Prop := (((((((-(975430154069684481849540 : ℚ)) + ((176608447815805949 : ℚ) * (x 2))) + ((476993254513360278 : ℚ) * (x 4))) + ((238487625745676250 : ℚ) * (x 5))) + ((-(195358808365370040 : ℚ)) * (x 6))) + ((841670780280 : ℚ) * (x 7))) ≤ (0 : ℚ))
def Predicate22 (x : ℕ → ℚ) : Prop := (((((((-(975416204375170345148532 : ℚ)) + ((176608419044762735 : ℚ) * (x 2))) + ((476994723595387282 : ℚ) * (x 4))) + ((238489133681956430 : ℚ) * (x 5))) + ((-(195303703949560296 : ℚ)) * (x 6))) + ((2388458243640 : ℚ) * (x 7))) ≤ (0 : ℚ))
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
    (no : ¬B6412JointH16Total.EncodedPass wf n₀ n₁ n₃ e) : PriceFailure x := by
  by_contra h; apply no; unfold PriceFailure at h; push_neg at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  unfold Predicate13 at h₁; unfold Predicate18 at h₂; unfold Predicate19 at h₃; unfold Predicate20 at h₄; unfold Predicate21 at h₅; unfold Predicate22 at h₆
  rw [a,b,c,d] at h₁; rw [w,a,b,c,d] at h₂ h₃ h₄ h₅ h₆
  refine ⟨(Int.cast_le (R:=ℚ)).mp (by push_cast; linarith only [h₁]),
    (Int.cast_le (R:=ℚ)).mp (by push_cast; linarith only [h₂]), fun qp hqp upper => ?_⟩
  rcases hqp with rfl|rfl <;> cases upper <;>
    exact (Int.cast_lt (R:=ℚ)).mp (by push_cast; norm_num [B6412JointH16Total.encodedMargin]; linarith only [h₃,h₄,h₅,h₆])
def P102 (x : ℕ→ℚ) : Prop := -1048575 + (3)* x 1 + (4)* x 3≤0
def P105 (x : ℕ→ℚ) : Prop := 5513704 + (-1)* x 2 + (-4)* x 4 + (-2)* x 5 + (2)* x 6≤0
def P107 (x : ℕ→ℚ) : Prop := 5397001 + (-1)* x 2≤0
def P109 (x : ℕ→ℚ) : Prop := -5535838 + (1)* x 2≤0
theorem exclude_rows (x : ℕ→ℚ) (source : NativeRows x) (r102 : P102 x) (r105 : P105 x) (r107 : P107 x) (r109 : P109 x)
    (f0 : PriceFailure x) (f1 : CompanionUpper x) (f2 : PolarLower x) (_f3 : flatWronskian.PriceFailure x) : False := by
  have h0 := source.row0; have h1 := source.row1; have h2 := source.row2; have h3 := source.row3
  have h4 := source.row4; have h5 := source.row5; have h6 := source.row6; have h7 := source.row7
  have h8 := source.row8; have h9 := source.row9; have h10 := source.row10; have h11 := source.row11
  have h12 := source.row12
  unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate3 at h3
  unfold Predicate4 at h4; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate7 at h7
  unfold Predicate8 at h8; unfold Predicate9 at h9; unfold Predicate10 at h10; unfold Predicate11 at h11
  unfold Predicate12 at h12; unfold P102 at r102; unfold P105 at r105; unfold P107 at r107; unfold P109 at r109
  unfold CompanionUpper Predicate14 Predicate17 at f1
  unfold PolarLower Predicate15 Predicate16 at f2
  rcases f0 with p|p|p|p|p|p
  · unfold Predicate13 at p; linarith only [h0,h1,h2,h3,h4,h5,h6,h11,r107,p]
  · unfold Predicate18 at p; linarith only [h0,h1,h2,h3,h4,h5,h6,h11,r107,r109,p]
  · unfold Predicate19 at p; rcases f1 with c|c <;> rcases f2 with u|u <;> linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,r102,r105,r107,r109,c,u,p]
  · unfold Predicate20 at p; rcases f1 with c|c <;> rcases f2 with u|u <;> linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,r102,r105,r107,r109,c,u,p]
  · unfold Predicate21 at p; rcases f1 with c|c <;> rcases f2 with u|u <;> linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,r102,r105,r107,r109,c,u,p]
  · unfold Predicate22 at p; rcases f1 with c|c <;> rcases f2 with u|u <;> linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,r102,r105,r107,r109,c,u,p]
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.flatWronskianJoint6412
