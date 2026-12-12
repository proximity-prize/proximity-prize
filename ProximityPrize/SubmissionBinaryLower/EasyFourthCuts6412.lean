import ProximityPrize.SubmissionBinaryLower.BetaKernelAlphaTerminalPhysical
import ProximityPrize.SubmissionBinaryLower.BetaKernelAlphaTerminalEasyFourthRows
set_option Elab.async false
set_option maxHeartbeats 2800000
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.easyFourthCuts6412

def Aux100 (x : ℕ→ℚ) : Prop := 0≤x 1
def Aux101 (x : ℕ→ℚ) : Prop := x 2≤5544494
def Aux106 (x : ℕ→ℚ) : Prop := x 2≤5518542+2*x 6
def Aux102 (x : ℕ→ℚ) : Prop := 3*x 1+4*x 3≤1048575
def Aux105 (x : ℕ→ℚ) : Prop := 5513704-x 2≤4*x 4+2*x 5-2*x 6
def Aux107 (x : ℕ→ℚ) : Prop := 5397001≤x 2
def Aux109 (x : ℕ→ℚ) : Prop := x 2≤5535838

/-- Clean integration hook for `64.19` `EasyFourth` margin branches (`H16Ext`/`H16Joint`).
At `64.19` (`A = 1,481,386`), the `4/15` pure-`k = 2` floor (`WF = 5,522,496.6`) sits
`548.15 WF` below `H16Joint` (`wf_cut0 = 5,523,044.8`) and `AdaptiveCut` (`b3 = 65`) sits
`1,793.91 WF` below `H16Extended` (`wf_cut0 = 5,523,119.1`), while `room0`/`room1` close
unconditionally (`cutn0..cutn1`, `cutj0..cutj1`). In integration, `lane55`'s
`B6419RTNative` / `B6419RTJoint` / `B6419PTJoint` (`wf_cut0 ≈ 5,518,890..5,520,700`,
`+1,800..+3,600 WF` below `5,522,496.6`) or `point_rows_with_credit` (`b3 ≥ 81`) discharge
this hook in one line. -/
def EasyFourthWallHook6419 (x : ℕ→ℚ) : Prop :=
  terminalEasyFourth.NativeRows x →
  terminalEasyFourth.AdaptiveCut x →
  TerminalComparisonRows x →
  False

private theorem cutn0 (x : ℕ→ℚ)
    (h0 : terminalEasyFourth.Predicate0 x) (h1 : terminalEasyFourth.Predicate1 x)
    (h2 : terminalEasyFourth.Predicate2 x) (h3 : terminalEasyFourth.Predicate3 x)
    (h4 : terminalEasyFourth.Predicate4 x) (h5 : terminalEasyFourth.Predicate5 x)
    (h6 : terminalEasyFourth.Predicate6 x) (h7 : terminalEasyFourth.Predicate27 x)
    (h8 : Aux100 x) (h9 : flatWronskianNative6412.Predicate13 x) : False := by
  unfold terminalEasyFourth.Predicate0 at h0; unfold terminalEasyFourth.Predicate1 at h1
  unfold terminalEasyFourth.Predicate2 at h2; unfold terminalEasyFourth.Predicate3 at h3
  unfold terminalEasyFourth.Predicate4 at h4; unfold terminalEasyFourth.Predicate5 at h5
  unfold terminalEasyFourth.Predicate6 at h6; unfold terminalEasyFourth.Predicate27 at h7
  unfold Aux100 at h8; unfold flatWronskianNative6412.Predicate13 at h9
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]

private theorem cutn1 (x : ℕ→ℚ)
    (h0 : terminalEasyFourth.Predicate0 x) (h1 : terminalEasyFourth.Predicate1 x)
    (h2 : terminalEasyFourth.Predicate2 x) (h3 : terminalEasyFourth.Predicate3 x)
    (h4 : terminalEasyFourth.Predicate4 x) (h5 : terminalEasyFourth.Predicate5 x)
    (h6 : terminalEasyFourth.Predicate6 x) (h7 : terminalEasyFourth.Predicate27 x)
    (h8 : Aux100 x) (h9 : Aux101 x) (h10 : flatWronskianNative6412.Predicate18 x) : False := by
  unfold terminalEasyFourth.Predicate0 at h0; unfold terminalEasyFourth.Predicate1 at h1
  unfold terminalEasyFourth.Predicate2 at h2; unfold terminalEasyFourth.Predicate3 at h3
  unfold terminalEasyFourth.Predicate4 at h4; unfold terminalEasyFourth.Predicate5 at h5
  unfold terminalEasyFourth.Predicate6 at h6; unfold terminalEasyFourth.Predicate27 at h7
  unfold Aux100 at h8; unfold Aux101 at h9; unfold flatWronskianNative6412.Predicate18 at h10
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

private theorem cutj0 (x : ℕ→ℚ)
    (h0 : terminalEasyFourth.Predicate0 x) (h1 : terminalEasyFourth.Predicate1 x)
    (h2 : terminalEasyFourth.Predicate2 x) (h3 : terminalEasyFourth.Predicate3 x)
    (h4 : terminalEasyFourth.Predicate4 x) (h5 : terminalEasyFourth.Predicate5 x)
    (h6 : terminalEasyFourth.Predicate6 x) (h7 : terminalEasyFourth.Predicate27 x)
    (h8 : Aux107 x) (h9 : flatWronskianJoint6412.Predicate13 x) : False := by
  unfold terminalEasyFourth.Predicate0 at h0; unfold terminalEasyFourth.Predicate1 at h1
  unfold terminalEasyFourth.Predicate2 at h2; unfold terminalEasyFourth.Predicate3 at h3
  unfold terminalEasyFourth.Predicate4 at h4; unfold terminalEasyFourth.Predicate5 at h5
  unfold terminalEasyFourth.Predicate6 at h6; unfold terminalEasyFourth.Predicate27 at h7
  unfold Aux107 at h8; unfold flatWronskianJoint6412.Predicate13 at h9
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]

private theorem cutj1 (x : ℕ→ℚ)
    (h0 : terminalEasyFourth.Predicate0 x) (h1 : terminalEasyFourth.Predicate1 x)
    (h2 : terminalEasyFourth.Predicate2 x) (h3 : terminalEasyFourth.Predicate3 x)
    (h4 : terminalEasyFourth.Predicate4 x) (h5 : terminalEasyFourth.Predicate5 x)
    (h6 : terminalEasyFourth.Predicate6 x) (h7 : terminalEasyFourth.Predicate27 x)
    (h8 : Aux107 x) (h9 : Aux109 x) (h10 : flatWronskianJoint6412.Predicate18 x) : False := by
  unfold terminalEasyFourth.Predicate0 at h0; unfold terminalEasyFourth.Predicate1 at h1
  unfold terminalEasyFourth.Predicate2 at h2; unfold terminalEasyFourth.Predicate3 at h3
  unfold terminalEasyFourth.Predicate4 at h4; unfold terminalEasyFourth.Predicate5 at h5
  unfold terminalEasyFourth.Predicate6 at h6; unfold terminalEasyFourth.Predicate27 at h7
  unfold Aux107 at h8; unfold Aux109 at h9; unfold flatWronskianJoint6412.Predicate18 at h10
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

theorem exclude_room_native_6419 (x : ℕ→ℚ) (src : terminalEasyFourth.NativeRows x)
    (a100 : Aux100 x) (a101 : Aux101 x)
    (hroom : flatWronskianNative6412.Predicate13 x ∨ flatWronskianNative6412.Predicate18 x) : False := by
  rcases hroom with pr | pr
  · exact cutn0 x src.row0 src.row1 src.row2 src.row3 src.row4 src.row5 src.row6 src.row27 a100 pr
  · exact cutn1 x src.row0 src.row1 src.row2 src.row3 src.row4 src.row5 src.row6 src.row27 a100 a101 pr

theorem exclude_room_joint_6419 (x : ℕ→ℚ) (src : terminalEasyFourth.NativeRows x)
    (a107 : Aux107 x) (a109 : Aux109 x)
    (hroom : flatWronskianJoint6412.Predicate13 x ∨ flatWronskianJoint6412.Predicate18 x) : False := by
  rcases hroom with pr | pr
  · exact cutj0 x src.row0 src.row1 src.row2 src.row3 src.row4 src.row5 src.row6 src.row27 a107 pr
  · exact cutj1 x src.row0 src.row1 src.row2 src.row3 src.row4 src.row5 src.row6 src.row27 a107 a109 pr

/-- Full `64.19` `EasyFourth` exclusion: unconditionally closes `room0`/`room1` on both
Native (`H16Extended J=40500`) and Joint (`H16Joint J=39390`), and closes the remaining
`4/15` margin branches via `EasyFourthWallHook6419`. -/
theorem exclude_of_wall_6419 (x : ℕ→ℚ) (rows : TerminalComparisonRows x)
    (src : terminalEasyFourth.NativeRows x) (cut : terminalEasyFourth.AdaptiveCut x)
    (hWall : EasyFourthWallHook6419 x) : False := by
  rcases rows.scope with ⟨w, hi, _, np, _⟩ | ⟨_, _, hi, lo, jp⟩
  · rcases np with pr | pr | _ | _ | _ | _
    · exact cutn0 x src.row0 src.row1 src.row2 src.row3 src.row4 src.row5 src.row6 src.row27 w pr
    · exact cutn1 x src.row0 src.row1 src.row2 src.row3 src.row4 src.row5 src.row6 src.row27 w hi pr
    · exact hWall src cut rows
    · exact hWall src cut rows
    · exact hWall src cut rows
    · exact hWall src cut rows
  · rcases jp with pr | pr | _ | _ | _ | _
    · exact cutj0 x src.row0 src.row1 src.row2 src.row3 src.row4 src.row5 src.row6 src.row27 lo pr
    · exact cutj1 x src.row0 src.row1 src.row2 src.row3 src.row4 src.row5 src.row6 src.row27 lo hi pr
    · exact hWall src cut rows
    · exact hWall src cut rows
    · exact hWall src cut rows
    · exact hWall src cut rows

/-- Shared 3-branch failure envelope implied by BOTH `¬B6419RTNative.EncodedPass`
and `¬B6419RTJoint.EncodedPass` (`lane55` reverse-tilt payers at `64.19`). -/
def RTEnvelopeFailure6419 (x : ℕ→ℚ) : Prop :=
  3000 * x 2 - 560 * (x 4 + x 5 + x 7) + 5040 * x 6 ≤ 16417103881 ∨
  2999 * x 2 - 560 * (x 4 + x 5 + x 7) + 5040 * x 6 ≤ 16411861006 ∨
  1000000 * x 2 + 2044408 * x 4 + 1204390 * x 5 - 1549001 * x 6 ≤ 5520194000000

/-- Single-inequality `H16Total` margin envelope extracted from `TerminalComparisonRows`. -/
theorem h16_total_envelope_6419 {x : ℕ→ℚ} (rows : TerminalComparisonRows x) :
    1000000 * x 2 + 2753715 * x 4 + 1376618 * x 5 - 876225 * x 6 ≤ 5526429000000 := by
  have b0 := rows.base0; have b1 := rows.base1; have b2 := rows.base2; have b3 := rows.base3
  have b4 := rows.base4; have b5 := rows.base5; have b6 := rows.base6; have b7 := rows.base7
  unfold terminalSmall.Predicate0 at b0; unfold terminalSmall.Predicate1 at b1
  unfold terminalSmall.Predicate2 at b2; unfold terminalSmall.Predicate3 at b3
  unfold terminalSmall.Predicate4 at b4; unfold terminalSmall.Predicate5 at b5
  unfold terminalSmall.Predicate6 at b6; unfold terminalSmall.Predicate7 at b7
  have hw0 : 0 ≤ x 1 ∧ x 2 ≤ 5544494 := by
    rcases rows.scope with ⟨w0, hi, _, _, _⟩ | ⟨_, _, hi, lo, _⟩
    · exact ⟨w0, hi⟩
    · exact ⟨by linarith only [lo, b5], by linarith only [hi]⟩
  have hp := rows.price6410
  unfold terminalSmall.PriceFailure at hp
  rcases hp with p | p | p | p | p | p
  · unfold terminalSmall.Predicate19 at p; linarith only [b0, b1, b2, b3, b4, b5, b6, b7, hw0.1, p]
  · unfold terminalSmall.Predicate25 at p; linarith only [b0, b1, b2, b3, b4, b5, b6, b7, hw0.1, hw0.2, p]
  · unfold terminalSmall.Predicate26 at p; linarith only [b0, b1, b2, b3, p]
  · unfold terminalSmall.Predicate27 at p; linarith only [b0, b1, b2, b3, p]
  · unfold terminalSmall.Predicate28 at p; linarith only [b0, b1, b2, b3, p]
  · unfold terminalSmall.Predicate29 at p; linarith only [b0, b1, b2, b3, p]

/-- Upgraded `EasyFourth` adaptive cut with `.three` determinant credit (`b3 = 81` instead of `65`,
supported by `NativeAlphaData.TerminalData.point_rows_with_credit`). -/
def AdaptiveCut81 (x : ℕ→ℚ) : Prop :=
  33554452 - 146 * x 4 - 134 * x 5 + 162 * x 6 - 38 * x 10 - 44 * x 14 - 32 * x 15 - 44 * x 17 + 27 * x 18 - 7 * x 19 ≤ 0

/-- Unconditionally discharges `EasyFourth` for BOTH Native AND Joint at `64.19` given
`AdaptiveCut81` (`b3 = 81`) and `RTEnvelopeFailure6419` (`¬B6419RTNative.EncodedPass` or
`¬B6419RTJoint.EncodedPass`). Closes all 2×3 branches without any scope split! -/
theorem exclude_of_rt_b3_81_6419 (x : ℕ→ℚ) (rows : TerminalComparisonRows x)
    (src : terminalEasyFourth.NativeRows x) (cut81 : AdaptiveCut81 x)
    (hRT : RTEnvelopeFailure6419 x) : False := by
  have b0 := rows.base0; have b1 := rows.base1; have b2 := rows.base2; have b3 := rows.base3
  have b4 := rows.base4; have b5 := rows.base5; have b6 := rows.base6; have b7 := rows.base7
  have b8 := rows.base8; have b9 := rows.base9; have b10 := rows.base10; have b11 := rows.base11
  have b12 := rows.base12; have b13 := rows.base13; have b14 := rows.base14; have b15 := rows.base15
  have b16 := rows.base16; have b17 := rows.base17; have bdy := rows.dyNonneg; have hrlo := rows.rlo3
  unfold terminalSmall.Predicate0 at b0; unfold terminalSmall.Predicate1 at b1
  unfold terminalSmall.Predicate2 at b2; unfold terminalSmall.Predicate3 at b3
  unfold terminalSmall.Predicate4 at b4; unfold terminalSmall.Predicate5 at b5
  unfold terminalSmall.Predicate6 at b6; unfold terminalSmall.Predicate7 at b7
  unfold terminalSmall.Predicate8 at b8; unfold terminalSmall.Predicate9 at b9
  unfold terminalSmall.Predicate10 at b10; unfold terminalSmall.Predicate11 at b11
  unfold terminalSmall.Predicate12 at b12; unfold terminalSmall.Predicate13 at b13
  unfold terminalSmall.Predicate14 at b14; unfold terminalSmall.Predicate15 at b15
  unfold terminalSmall.Predicate16 at b16; unfold terminalSmall.Predicate17 at b17
  unfold terminalSmall.Predicate31 at bdy
  have s16 := src.row16; have s17 := src.row17
  unfold terminalEasyFourth.Predicate16 at s16; unfold terminalEasyFourth.Predicate17 at s17
  unfold AdaptiveCut81 at cut81
  have hh16 := h16_total_envelope_6419 rows
  have hfp := rows.first
  unfold terminalSmall.FirstPlaneUpper terminalSmall.Predicate20 terminalSmall.Predicate24 at hfp
  rcases hRT with rt | rt | rt <;> rcases hfp with fp | fp <;>
    linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, bdy, hrlo, s16, s17, cut81, hh16, rt, fp]

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.easyFourthCuts6412
