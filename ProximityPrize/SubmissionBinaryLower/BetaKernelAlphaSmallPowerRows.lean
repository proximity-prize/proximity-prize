import Mathlib.Tactic.Linarith
import ProximityPrize.SubmissionBinaryLower.BetaKernelFlatWronskianRowsNative6412
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 2400000
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.alphaSmallPower
def Predicate0 (x : ℕ → ℚ) : Prop := ((x 4) ≥ (0 : ℚ))
def Predicate1 (x : ℕ → ℚ) : Prop := ((x 6) ≥ (0 : ℚ))
def Predicate2 (x : ℕ → ℚ) : Prop := ((x 7) ≥ (0 : ℚ))
def Predicate3 (x : ℕ → ℚ) : Prop := (((x 7) + ((3 : ℚ) * (x 6))) ≤ (75002 : ℚ))
def Predicate4 (x : ℕ → ℚ) : Prop := ((x 2) = ((x 1) + (5242874 : ℚ)))
def Predicate5 (x : ℕ → ℚ) : Prop := ((x 3) = ((x 4) + (x 5)))
def Predicate6 (x : ℕ → ℚ) : Prop := (((x 1) + ((2 : ℚ) * (x 3))) < (421270 : ℚ))
def Predicate7 (x : ℕ → ℚ) : Prop := ((x 8) ≤ (x 1))
def Predicate8 (x : ℕ → ℚ) : Prop := (((x 9) + (2 : ℚ)) ≤ (x 1))
def Predicate9 (x : ℕ → ℚ) : Prop := ((x 12) ≥ (0 : ℚ))
def Predicate10 (x : ℕ → ℚ) : Prop := (((x 10) + (x 12) + (5 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
def Predicate11 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 13)) + (x 12) + (3 : ℚ)) ≤ ((2 : ℚ) * (x 1)))
def Predicate12 (x : ℕ → ℚ) : Prop := ((x 13) = ((x 15) + ((2 : ℚ) * (x 16))))
def Predicate13 (x : ℕ → ℚ) : Prop := (((3 : ℚ) * (x 14)) ≥ ((1572864 : ℚ) - ((3 : ℚ) * (x 10)) - (x 8) - ((9 : ℚ) * (x 3))))
def Predicate14 (x : ℕ → ℚ) : Prop := (((2 : ℚ) * (x 19)) ≤ (((x 8) + (x 9)) - (x 15) - (1 : ℚ)))
def Predicate15 (x : ℕ → ℚ) : Prop := (((2 : ℚ) * (((1048576 : ℚ) + (x 13)) - (x 11))) ≤ (((2 : ℚ) * (x 10)) + (x 19) + ((x 15) / (2 : ℚ)) + ((10 : ℚ) * (x 3)) + ((-8 : ℚ) * (x 6))))
def Predicate16 (x : ℕ → ℚ) : Prop := ((((((206115319 : ℚ) + ((-(160 : ℚ)) * (x 4))) + ((-(160 : ℚ)) * (x 5))) + ((1940 : ℚ) * (x 6))) + ((-(160 : ℚ)) * (x 7))) < (0 : ℚ))
def Predicate17 (x : ℕ → ℚ) : Prop := ((x 11) ≤ ((x 13) + (x 1) + (-4 : ℚ)))
def Predicate18 (x : ℕ → ℚ) : Prop := ((x 11) ≤ (x 10))
def Predicate19 (x : ℕ → ℚ) : Prop := (((x 19) + (x 14)) ≤ ((x 16) + ((x 1) / (2 : ℚ)) + (-2 : ℚ)))
def Predicate20 (x : ℕ → ℚ) : Prop := (((x 19) + (x 14)) ≤ ((x 16) + ((((x 9) + (x 1)) - (x 13)) / (2 : ℚ)) + (-((x 12) / (4 : ℚ))) + (-((7 : ℚ) / (4 : ℚ)))))
def Predicate21 (x : ℕ → ℚ) : Prop := ((x 11) ≤ (((2 : ℚ) * (x 8)) + ((4 : ℚ) * (x 14))))
def Predicate22 (x : ℕ → ℚ) : Prop := ((x 11) ≤ (((2 : ℚ) * (x 13)) + ((2 : ℚ) * (x 12)) + (-2 : ℚ)))
def Predicate23 (x : ℕ → ℚ) : Prop := (((((((211358194 : ℚ) + ((-(1 : ℚ)) * (x 2))) + ((-(160 : ℚ)) * (x 4))) + ((-(160 : ℚ)) * (x 5))) + ((1940 : ℚ) * (x 6))) + ((-(160 : ℚ)) * (x 7))) < (0 : ℚ))
def Predicate24 (x : ℕ → ℚ) : Prop := (((((((-(21541067527994279299652 : ℚ)) + ((3897828614895838 : ℚ) * (x 2))) + ((10733513081111996 : ℚ) * (x 4))) + ((5365823801004356 : ℚ) * (x 5))) + ((-(3415371313416986 : ℚ)) * (x 6))) + ((4708424560 : ℚ) * (x 7))) ≤ (0 : ℚ))
def Predicate25 (x : ℕ → ℚ) : Prop := (((((((-(21541035924691239555738 : ℚ)) + ((3897828177470696 : ℚ) * (x 2))) + ((10733516270788754 : ℚ) * (x 4))) + ((5365827593057234 : ℚ) * (x 5))) + ((-(3415195363687052 : ℚ)) * (x 6))) + ((9102643680 : ℚ) * (x 7))) ≤ (0 : ℚ))
def Predicate26 (x : ℕ → ℚ) : Prop := (((((((-(43082135032053990529270 : ℚ)) + ((7795657225460734 : ℚ) * (x 2))) + ((21467026150297830 : ℚ) * (x 4))) + ((10731647596046670 : ℚ) * (x 5))) + ((-(6830742623039108 : ℚ)) * (x 6))) + ((9416849120 : ℚ) * (x 7))) ≤ (0 : ℚ))
def Predicate27 (x : ℕ → ℚ) : Prop := (((((((-(43082071825447911041442 : ℚ)) + ((7795656350610450 : ℚ) * (x 2))) + ((21467032529651346 : ℚ) * (x 4))) + ((10731655180152426 : ℚ) * (x 5))) + ((-(6830390723579240 : ℚ)) * (x 6))) + ((18205287360 : ℚ) * (x 7))) ≤ (0 : ℚ))
def JointLo (x : ℕ → ℚ) : Prop := ((5405001 : ℚ) ≤ (x 2))
def Predicate28 (x : ℕ → ℚ) : Prop := 2097152+18*x 6+3*x 15+4*x 16+2*x 19 ≤ x 8+4*x 10+2*x 11+11*x 4+10*x 5

def ThirdOrder (x : ℕ → ℚ) : Prop := 524288 + 4*x 6 ≤ x 14 + x 10 + 3*x 3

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
  resultant : Predicate28 x
  thirdOrder : ThirdOrder x
def PriceFailure (x : ℕ → ℚ) : Prop := Predicate16 x ∨ Predicate23 x ∨ Predicate24 x ∨ Predicate25 x ∨ Predicate26 x ∨ Predicate27 x
def CompanionUpper (x : ℕ → ℚ) : Prop := Predicate17 x ∨ Predicate22 x
def PolarUpper (x : ℕ → ℚ) : Prop := Predicate18 x ∨ Predicate21 x
def FirstPlaneUpper (x : ℕ → ℚ) : Prop := Predicate19 x ∨ Predicate20 x
def PT6418_R1 (x : ℕ → ℚ) : Prop := (2924239319 : ℚ) - 400 * x 2 - 560 * (x 4 + x 5 + x 7) + 11840 * x 6 < 0
def PT6418_R2 (x : ℕ → ℚ) : Prop := (2929482194 : ℚ) - 401 * x 2 - 560 * (x 4 + x 5 + x 7) + 11840 * x 6 < 0
def PT6418_Q1T (x : ℕ → ℚ) : Prop :=
  (-862257299336252375170122 : ℚ) + 155933538815479078 * x 2 + 451090386327679286 * x 4 +
    219298502099965486 * x 5 - 153457324117417496 * x 6 + 900858490560 * x 7 ≤ 0
def PT6418_Q1F (x : ℕ → ℚ) : Prop :=
  (-862274824574349064152362 : ℚ) + 155936078864193148 * x 2 + 451097225552130156 * x 4 +
    219301710743598856 * x 5 - 153476047575948336 * x 6 + 571209824360 * x 7 ≤ 0
def PT6418_Q2T (x : ℕ → ℚ) : Prop :=
  (-1724514597810218900032190 : ℚ) + 311867077475018154 * x 2 + 902180772204253170 * x 4 +
    438597003980625670 * x 5 - 306914648081356888 * x 6 + 1801716981120 * x 7 ≤ 0
def PT6418_Q2F (x : ℕ → ℚ) : Prop :=
  (-1724549648286412277996670 : ℚ) + 311872157572446294 * x 2 + 902194450653154910 * x 4 +
    438603421267892410 * x 5 - 306952094998418568 * x 6 + 1142419648720 * x 7 ≤ 0
def PTPriceFailure6418 (x : ℕ → ℚ) : Prop :=
  PT6418_R1 x ∨ PT6418_R2 x ∨ PT6418_Q1T x ∨ PT6418_Q1F x ∨ PT6418_Q2T x ∨ PT6418_Q2F x
private theorem cutJ0 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate3 x) (h4 : Predicate5 x) (h5 : Predicate6 x) (h6 : Predicate7 x) (h7 : Predicate9 x) (h8 : Predicate10 x) (h9 : Predicate12 x) (h10 : Predicate13 x) (h11 : Predicate15 x) (h12 : JointLo x) (h13 : Predicate16 x) (h14 : Predicate17 x) (h15 : Predicate18 x) (h16 : Predicate19 x) : False := by unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate3 at h3; unfold Predicate5 at h4; unfold Predicate6 at h5; unfold Predicate7 at h6; unfold Predicate9 at h7; unfold Predicate10 at h8; unfold Predicate12 at h9; unfold Predicate13 at h10; unfold Predicate15 at h11; unfold JointLo at h12; unfold Predicate16 at h13; unfold Predicate17 at h14; unfold Predicate18 at h15; unfold Predicate19 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem cutJ1 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate3 x) (h4 : Predicate5 x) (h5 : Predicate6 x) (h6 : Predicate7 x) (h7 : Predicate8 x) (h8 : Predicate9 x) (h9 : Predicate10 x) (h10 : Predicate14 x) (h11 : Predicate15 x) (h12 : JointLo x) (h13 : Predicate16 x) (h14 : Predicate17 x) : False := by unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate3 at h3; unfold Predicate5 at h4; unfold Predicate6 at h5; unfold Predicate7 at h6; unfold Predicate8 at h7; unfold Predicate9 at h8; unfold Predicate10 at h9; unfold Predicate14 at h10; unfold Predicate15 at h11; unfold JointLo at h12; unfold Predicate16 at h13; unfold Predicate17 at h14; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14]
private theorem cutJ2 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate3 x) (h4 : Predicate5 x) (h5 : Predicate6 x) (h6 : Predicate7 x) (h7 : Predicate9 x) (h8 : Predicate10 x) (h9 : Predicate11 x) (h10 : Predicate12 x) (h11 : Predicate15 x) (h12 : JointLo x) (h13 : Predicate16 x) (h14 : Predicate17 x) (h15 : Predicate21 x) (h16 : Predicate19 x) : False := by unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate3 at h3; unfold Predicate5 at h4; unfold Predicate6 at h5; unfold Predicate7 at h6; unfold Predicate9 at h7; unfold Predicate10 at h8; unfold Predicate11 at h9; unfold Predicate12 at h10; unfold Predicate15 at h11; unfold JointLo at h12; unfold Predicate16 at h13; unfold Predicate17 at h14; unfold Predicate21 at h15; unfold Predicate19 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem cutJ3 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate3 x) (h4 : Predicate5 x) (h5 : Predicate6 x) (h6 : Predicate7 x) (h7 : Predicate9 x) (h8 : Predicate10 x) (h9 : Predicate12 x) (h10 : Predicate13 x) (h11 : Predicate15 x) (h12 : JointLo x) (h13 : Predicate16 x) (h14 : Predicate22 x) (h15 : Predicate18 x) (h16 : Predicate19 x) : False := by unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate3 at h3; unfold Predicate5 at h4; unfold Predicate6 at h5; unfold Predicate7 at h6; unfold Predicate9 at h7; unfold Predicate10 at h8; unfold Predicate12 at h9; unfold Predicate13 at h10; unfold Predicate15 at h11; unfold JointLo at h12; unfold Predicate16 at h13; unfold Predicate22 at h14; unfold Predicate18 at h15; unfold Predicate19 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem cutJ4 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate3 x) (h4 : Predicate5 x) (h5 : Predicate6 x) (h6 : Predicate7 x) (h7 : Predicate8 x) (h8 : Predicate9 x) (h9 : Predicate10 x) (h10 : Predicate14 x) (h11 : Predicate15 x) (h12 : JointLo x) (h13 : Predicate16 x) (h14 : Predicate22 x) (h15 : Predicate18 x) : False := by unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate3 at h3; unfold Predicate5 at h4; unfold Predicate6 at h5; unfold Predicate7 at h6; unfold Predicate8 at h7; unfold Predicate9 at h8; unfold Predicate10 at h9; unfold Predicate14 at h10; unfold Predicate15 at h11; unfold JointLo at h12; unfold Predicate16 at h13; unfold Predicate22 at h14; unfold Predicate18 at h15; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15]
private theorem cutJ5 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate3 x) (h4 : Predicate5 x) (h5 : Predicate6 x) (h6 : Predicate7 x) (h7 : Predicate9 x) (h8 : Predicate10 x) (h9 : Predicate11 x) (h10 : Predicate12 x) (h11 : Predicate13 x) (h12 : Predicate15 x) (h13 : JointLo x) (h14 : Predicate16 x) (h15 : Predicate22 x) (h16 : Predicate19 x) : False := by unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate3 at h3; unfold Predicate5 at h4; unfold Predicate6 at h5; unfold Predicate7 at h6; unfold Predicate9 at h7; unfold Predicate10 at h8; unfold Predicate11 at h9; unfold Predicate12 at h10; unfold Predicate13 at h11; unfold Predicate15 at h12; unfold JointLo at h13; unfold Predicate16 at h14; unfold Predicate22 at h15; unfold Predicate19 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem cutJ6 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate3 x) (h4 : Predicate5 x) (h5 : Predicate6 x) (h6 : Predicate7 x) (h7 : Predicate8 x) (h8 : Predicate9 x) (h9 : Predicate10 x) (h10 : Predicate11 x) (h11 : Predicate12 x) (h12 : Predicate13 x) (h13 : Predicate15 x) (h14 : JointLo x) (h15 : Predicate16 x) (h16 : Predicate22 x) (h17 : Predicate20 x) : False := by unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate3 at h3; unfold Predicate5 at h4; unfold Predicate6 at h5; unfold Predicate7 at h6; unfold Predicate8 at h7; unfold Predicate9 at h8; unfold Predicate10 at h9; unfold Predicate11 at h10; unfold Predicate12 at h11; unfold Predicate13 at h12; unfold Predicate15 at h13; unfold JointLo at h14; unfold Predicate16 at h15; unfold Predicate22 at h16; unfold Predicate20 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cutJ7 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate3 x) (h4 : Predicate4 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h7 : Predicate9 x) (h8 : JointLo x) (h9 : Predicate23 x) : False := by unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate3 at h3; unfold Predicate4 at h4; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate9 at h7; unfold JointLo at h8; unfold Predicate23 at h9; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9]
private theorem cutJ8 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate4 x) (h4 : Predicate5 x) (h5 : Predicate7 x) (h6 : Predicate8 x) (h7 : Predicate9 x) (h8 : Predicate10 x) (h9 : Predicate14 x) (h10 : Predicate15 x) (h11 : JointLo x) (h12 : Predicate24 x) (h13 : Predicate17 x) : False := by unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate4 at h3; unfold Predicate5 at h4; unfold Predicate7 at h5; unfold Predicate8 at h6; unfold Predicate9 at h7; unfold Predicate10 at h8; unfold Predicate14 at h9; unfold Predicate15 at h10; unfold JointLo at h11; unfold Predicate24 at h12; unfold Predicate17 at h13; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13]
private theorem cutJ9 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate4 x) (h4 : Predicate5 x) (h5 : Predicate7 x) (h6 : Predicate9 x) (h7 : Predicate10 x) (h8 : Predicate11 x) (h9 : Predicate12 x) (h10 : Predicate15 x) (h11 : JointLo x) (h12 : Predicate24 x) (h13 : Predicate17 x) (h14 : Predicate21 x) (h15 : Predicate19 x) : False := by unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate4 at h3; unfold Predicate5 at h4; unfold Predicate7 at h5; unfold Predicate9 at h6; unfold Predicate10 at h7; unfold Predicate11 at h8; unfold Predicate12 at h9; unfold Predicate15 at h10; unfold JointLo at h11; unfold Predicate24 at h12; unfold Predicate17 at h13; unfold Predicate21 at h14; unfold Predicate19 at h15; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15]
private theorem cutJ10 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate4 x) (h4 : Predicate5 x) (h5 : Predicate7 x) (h6 : Predicate8 x) (h7 : Predicate9 x) (h8 : Predicate10 x) (h9 : Predicate14 x) (h10 : Predicate15 x) (h11 : JointLo x) (h12 : Predicate24 x) (h13 : Predicate22 x) (h14 : Predicate18 x) : False := by unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate4 at h3; unfold Predicate5 at h4; unfold Predicate7 at h5; unfold Predicate8 at h6; unfold Predicate9 at h7; unfold Predicate10 at h8; unfold Predicate14 at h9; unfold Predicate15 at h10; unfold JointLo at h11; unfold Predicate24 at h12; unfold Predicate22 at h13; unfold Predicate18 at h14; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14]
private theorem cutJ11 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate4 x) (h4 : Predicate5 x) (h5 : Predicate7 x) (h6 : Predicate9 x) (h7 : Predicate10 x) (h8 : Predicate11 x) (h9 : Predicate12 x) (h10 : Predicate13 x) (h11 : Predicate15 x) (h12 : JointLo x) (h13 : Predicate24 x) (h14 : Predicate22 x) (h15 : Predicate21 x) (h16 : Predicate19 x) : False := by unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate4 at h3; unfold Predicate5 at h4; unfold Predicate7 at h5; unfold Predicate9 at h6; unfold Predicate10 at h7; unfold Predicate11 at h8; unfold Predicate12 at h9; unfold Predicate13 at h10; unfold Predicate15 at h11; unfold JointLo at h12; unfold Predicate24 at h13; unfold Predicate22 at h14; unfold Predicate21 at h15; unfold Predicate19 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem cutJ12 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate4 x) (h4 : Predicate5 x) (h5 : Predicate7 x) (h6 : Predicate8 x) (h7 : Predicate9 x) (h8 : Predicate10 x) (h9 : Predicate11 x) (h10 : Predicate12 x) (h11 : Predicate13 x) (h12 : Predicate15 x) (h13 : JointLo x) (h14 : Predicate24 x) (h15 : Predicate22 x) (h16 : Predicate21 x) (h17 : Predicate20 x) : False := by unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate4 at h3; unfold Predicate5 at h4; unfold Predicate7 at h5; unfold Predicate8 at h6; unfold Predicate9 at h7; unfold Predicate10 at h8; unfold Predicate11 at h9; unfold Predicate12 at h10; unfold Predicate13 at h11; unfold Predicate15 at h12; unfold JointLo at h13; unfold Predicate24 at h14; unfold Predicate22 at h15; unfold Predicate21 at h16; unfold Predicate20 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cutJ13 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate4 x) (h4 : Predicate5 x) (h5 : Predicate7 x) (h6 : Predicate8 x) (h7 : Predicate9 x) (h8 : Predicate10 x) (h9 : Predicate14 x) (h10 : Predicate15 x) (h11 : JointLo x) (h12 : Predicate25 x) (h13 : Predicate17 x) : False := by unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate4 at h3; unfold Predicate5 at h4; unfold Predicate7 at h5; unfold Predicate8 at h6; unfold Predicate9 at h7; unfold Predicate10 at h8; unfold Predicate14 at h9; unfold Predicate15 at h10; unfold JointLo at h11; unfold Predicate25 at h12; unfold Predicate17 at h13; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13]
private theorem cutJ14 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate4 x) (h4 : Predicate5 x) (h5 : Predicate7 x) (h6 : Predicate9 x) (h7 : Predicate10 x) (h8 : Predicate11 x) (h9 : Predicate12 x) (h10 : Predicate15 x) (h11 : JointLo x) (h12 : Predicate25 x) (h13 : Predicate17 x) (h14 : Predicate21 x) (h15 : Predicate19 x) : False := by unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate4 at h3; unfold Predicate5 at h4; unfold Predicate7 at h5; unfold Predicate9 at h6; unfold Predicate10 at h7; unfold Predicate11 at h8; unfold Predicate12 at h9; unfold Predicate15 at h10; unfold JointLo at h11; unfold Predicate25 at h12; unfold Predicate17 at h13; unfold Predicate21 at h14; unfold Predicate19 at h15; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15]
private theorem cutJ15 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate4 x) (h4 : Predicate5 x) (h5 : Predicate7 x) (h6 : Predicate8 x) (h7 : Predicate9 x) (h8 : Predicate10 x) (h9 : Predicate14 x) (h10 : Predicate15 x) (h11 : JointLo x) (h12 : Predicate25 x) (h13 : Predicate22 x) (h14 : Predicate18 x) : False := by unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate4 at h3; unfold Predicate5 at h4; unfold Predicate7 at h5; unfold Predicate8 at h6; unfold Predicate9 at h7; unfold Predicate10 at h8; unfold Predicate14 at h9; unfold Predicate15 at h10; unfold JointLo at h11; unfold Predicate25 at h12; unfold Predicate22 at h13; unfold Predicate18 at h14; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14]
private theorem cutJ16 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate4 x) (h4 : Predicate5 x) (h5 : Predicate7 x) (h6 : Predicate9 x) (h7 : Predicate10 x) (h8 : Predicate11 x) (h9 : Predicate12 x) (h10 : Predicate13 x) (h11 : Predicate15 x) (h12 : JointLo x) (h13 : Predicate25 x) (h14 : Predicate22 x) (h15 : Predicate21 x) (h16 : Predicate19 x) : False := by unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate4 at h3; unfold Predicate5 at h4; unfold Predicate7 at h5; unfold Predicate9 at h6; unfold Predicate10 at h7; unfold Predicate11 at h8; unfold Predicate12 at h9; unfold Predicate13 at h10; unfold Predicate15 at h11; unfold JointLo at h12; unfold Predicate25 at h13; unfold Predicate22 at h14; unfold Predicate21 at h15; unfold Predicate19 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem cutJ17 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate4 x) (h4 : Predicate5 x) (h5 : Predicate7 x) (h6 : Predicate8 x) (h7 : Predicate9 x) (h8 : Predicate10 x) (h9 : Predicate11 x) (h10 : Predicate12 x) (h11 : Predicate13 x) (h12 : Predicate15 x) (h13 : JointLo x) (h14 : Predicate25 x) (h15 : Predicate22 x) (h16 : Predicate21 x) (h17 : Predicate20 x) : False := by unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate4 at h3; unfold Predicate5 at h4; unfold Predicate7 at h5; unfold Predicate8 at h6; unfold Predicate9 at h7; unfold Predicate10 at h8; unfold Predicate11 at h9; unfold Predicate12 at h10; unfold Predicate13 at h11; unfold Predicate15 at h12; unfold JointLo at h13; unfold Predicate25 at h14; unfold Predicate22 at h15; unfold Predicate21 at h16; unfold Predicate20 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cutJ18 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate4 x) (h4 : Predicate5 x) (h5 : Predicate7 x) (h6 : Predicate8 x) (h7 : Predicate9 x) (h8 : Predicate10 x) (h9 : Predicate14 x) (h10 : Predicate15 x) (h11 : JointLo x) (h12 : Predicate26 x) (h13 : Predicate17 x) : False := by unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate4 at h3; unfold Predicate5 at h4; unfold Predicate7 at h5; unfold Predicate8 at h6; unfold Predicate9 at h7; unfold Predicate10 at h8; unfold Predicate14 at h9; unfold Predicate15 at h10; unfold JointLo at h11; unfold Predicate26 at h12; unfold Predicate17 at h13; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13]
private theorem cutJ19 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate4 x) (h4 : Predicate5 x) (h5 : Predicate7 x) (h6 : Predicate9 x) (h7 : Predicate10 x) (h8 : Predicate11 x) (h9 : Predicate12 x) (h10 : Predicate15 x) (h11 : JointLo x) (h12 : Predicate26 x) (h13 : Predicate17 x) (h14 : Predicate21 x) (h15 : Predicate19 x) : False := by unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate4 at h3; unfold Predicate5 at h4; unfold Predicate7 at h5; unfold Predicate9 at h6; unfold Predicate10 at h7; unfold Predicate11 at h8; unfold Predicate12 at h9; unfold Predicate15 at h10; unfold JointLo at h11; unfold Predicate26 at h12; unfold Predicate17 at h13; unfold Predicate21 at h14; unfold Predicate19 at h15; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15]
private theorem cutJ20 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate4 x) (h4 : Predicate5 x) (h5 : Predicate7 x) (h6 : Predicate8 x) (h7 : Predicate9 x) (h8 : Predicate10 x) (h9 : Predicate14 x) (h10 : Predicate15 x) (h11 : JointLo x) (h12 : Predicate26 x) (h13 : Predicate22 x) (h14 : Predicate18 x) : False := by unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate4 at h3; unfold Predicate5 at h4; unfold Predicate7 at h5; unfold Predicate8 at h6; unfold Predicate9 at h7; unfold Predicate10 at h8; unfold Predicate14 at h9; unfold Predicate15 at h10; unfold JointLo at h11; unfold Predicate26 at h12; unfold Predicate22 at h13; unfold Predicate18 at h14; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14]
private theorem cutJ21 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate4 x) (h4 : Predicate5 x) (h5 : Predicate7 x) (h6 : Predicate9 x) (h7 : Predicate10 x) (h8 : Predicate11 x) (h9 : Predicate12 x) (h10 : Predicate13 x) (h11 : Predicate15 x) (h12 : JointLo x) (h13 : Predicate26 x) (h14 : Predicate22 x) (h15 : Predicate21 x) (h16 : Predicate19 x) : False := by unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate4 at h3; unfold Predicate5 at h4; unfold Predicate7 at h5; unfold Predicate9 at h6; unfold Predicate10 at h7; unfold Predicate11 at h8; unfold Predicate12 at h9; unfold Predicate13 at h10; unfold Predicate15 at h11; unfold JointLo at h12; unfold Predicate26 at h13; unfold Predicate22 at h14; unfold Predicate21 at h15; unfold Predicate19 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem cutJ22 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate4 x) (h4 : Predicate5 x) (h5 : Predicate7 x) (h6 : Predicate8 x) (h7 : Predicate9 x) (h8 : Predicate10 x) (h9 : Predicate11 x) (h10 : Predicate12 x) (h11 : Predicate13 x) (h12 : Predicate15 x) (h13 : JointLo x) (h14 : Predicate26 x) (h15 : Predicate22 x) (h16 : Predicate21 x) (h17 : Predicate20 x) : False := by unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate4 at h3; unfold Predicate5 at h4; unfold Predicate7 at h5; unfold Predicate8 at h6; unfold Predicate9 at h7; unfold Predicate10 at h8; unfold Predicate11 at h9; unfold Predicate12 at h10; unfold Predicate13 at h11; unfold Predicate15 at h12; unfold JointLo at h13; unfold Predicate26 at h14; unfold Predicate22 at h15; unfold Predicate21 at h16; unfold Predicate20 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
private theorem cutJ23 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate4 x) (h4 : Predicate5 x) (h5 : Predicate7 x) (h6 : Predicate8 x) (h7 : Predicate9 x) (h8 : Predicate10 x) (h9 : Predicate14 x) (h10 : Predicate15 x) (h11 : JointLo x) (h12 : Predicate27 x) (h13 : Predicate17 x) : False := by unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate4 at h3; unfold Predicate5 at h4; unfold Predicate7 at h5; unfold Predicate8 at h6; unfold Predicate9 at h7; unfold Predicate10 at h8; unfold Predicate14 at h9; unfold Predicate15 at h10; unfold JointLo at h11; unfold Predicate27 at h12; unfold Predicate17 at h13; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13]
private theorem cutJ24 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate4 x) (h4 : Predicate5 x) (h5 : Predicate7 x) (h6 : Predicate9 x) (h7 : Predicate10 x) (h8 : Predicate11 x) (h9 : Predicate12 x) (h10 : Predicate15 x) (h11 : JointLo x) (h12 : Predicate27 x) (h13 : Predicate17 x) (h14 : Predicate21 x) (h15 : Predicate19 x) : False := by unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate4 at h3; unfold Predicate5 at h4; unfold Predicate7 at h5; unfold Predicate9 at h6; unfold Predicate10 at h7; unfold Predicate11 at h8; unfold Predicate12 at h9; unfold Predicate15 at h10; unfold JointLo at h11; unfold Predicate27 at h12; unfold Predicate17 at h13; unfold Predicate21 at h14; unfold Predicate19 at h15; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15]
private theorem cutJ25 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate4 x) (h4 : Predicate5 x) (h5 : Predicate7 x) (h6 : Predicate8 x) (h7 : Predicate9 x) (h8 : Predicate10 x) (h9 : Predicate14 x) (h10 : Predicate15 x) (h11 : JointLo x) (h12 : Predicate27 x) (h13 : Predicate22 x) (h14 : Predicate18 x) : False := by unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate4 at h3; unfold Predicate5 at h4; unfold Predicate7 at h5; unfold Predicate8 at h6; unfold Predicate9 at h7; unfold Predicate10 at h8; unfold Predicate14 at h9; unfold Predicate15 at h10; unfold JointLo at h11; unfold Predicate27 at h12; unfold Predicate22 at h13; unfold Predicate18 at h14; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14]
private theorem cutJ26 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate4 x) (h4 : Predicate5 x) (h5 : Predicate7 x) (h6 : Predicate9 x) (h7 : Predicate10 x) (h8 : Predicate11 x) (h9 : Predicate12 x) (h10 : Predicate13 x) (h11 : Predicate15 x) (h12 : JointLo x) (h13 : Predicate27 x) (h14 : Predicate22 x) (h15 : Predicate21 x) (h16 : Predicate19 x) : False := by unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate4 at h3; unfold Predicate5 at h4; unfold Predicate7 at h5; unfold Predicate9 at h6; unfold Predicate10 at h7; unfold Predicate11 at h8; unfold Predicate12 at h9; unfold Predicate13 at h10; unfold Predicate15 at h11; unfold JointLo at h12; unfold Predicate27 at h13; unfold Predicate22 at h14; unfold Predicate21 at h15; unfold Predicate19 at h16; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]
private theorem cutJ27 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate4 x) (h4 : Predicate5 x) (h5 : Predicate7 x) (h6 : Predicate8 x) (h7 : Predicate9 x) (h8 : Predicate10 x) (h9 : Predicate11 x) (h10 : Predicate12 x) (h11 : Predicate13 x) (h12 : Predicate15 x) (h13 : JointLo x) (h14 : Predicate27 x) (h15 : Predicate22 x) (h16 : Predicate21 x) (h17 : Predicate20 x) : False := by unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate4 at h3; unfold Predicate5 at h4; unfold Predicate7 at h5; unfold Predicate8 at h6; unfold Predicate9 at h7; unfold Predicate10 at h8; unfold Predicate11 at h9; unfold Predicate12 at h10; unfold Predicate13 at h11; unfold Predicate15 at h12; unfold JointLo at h13; unfold Predicate27 at h14; unfold Predicate22 at h15; unfold Predicate21 at h16; unfold Predicate20 at h17; linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
/-- Unconditional `64.18` Joint (`5405001 ≤ WF`) closure for `AlphaSmallPower` (`+5,447.06 WF` vs `H16Total`). -/
theorem exclude_rows_joint6418 (x : ℕ → ℚ) (_hx : x 0 = 1) (source : NativeRows x)
    (hlo : JointLo x)
    (rows0 : PriceFailure x) (rows1 : CompanionUpper x) (rows2 : PolarUpper x) (rows3 : FirstPlaneUpper x) : False := by
  rcases rows0 with p|p|p|p|p|p <;> rcases rows1 with h|h <;> rcases rows2 with u|u <;> rcases rows3 with v|v
  · exact cutJ0 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row7 source.row9 source.row10 source.row12 source.row13 source.row15 hlo p h u v
  · exact cutJ1 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row7 source.row8 source.row9 source.row10 source.row14 source.row15 hlo p h
  · exact cutJ2 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row7 source.row9 source.row10 source.row11 source.row12 source.row15 hlo p h u v
  · exact cutJ1 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row7 source.row8 source.row9 source.row10 source.row14 source.row15 hlo p h
  · exact cutJ3 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row7 source.row9 source.row10 source.row12 source.row13 source.row15 hlo p h u v
  · exact cutJ4 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row7 source.row8 source.row9 source.row10 source.row14 source.row15 hlo p h u
  · exact cutJ5 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row7 source.row9 source.row10 source.row11 source.row12 source.row13 source.row15 hlo p h v
  · exact cutJ6 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row7 source.row8 source.row9 source.row10 source.row11 source.row12 source.row13 source.row15 hlo p h v
  · exact cutJ7 x source.row0 source.row1 source.row2 source.row3 source.row4 source.row5 source.row6 source.row9 hlo p
  · exact cutJ7 x source.row0 source.row1 source.row2 source.row3 source.row4 source.row5 source.row6 source.row9 hlo p
  · exact cutJ7 x source.row0 source.row1 source.row2 source.row3 source.row4 source.row5 source.row6 source.row9 hlo p
  · exact cutJ7 x source.row0 source.row1 source.row2 source.row3 source.row4 source.row5 source.row6 source.row9 hlo p
  · exact cutJ7 x source.row0 source.row1 source.row2 source.row3 source.row4 source.row5 source.row6 source.row9 hlo p
  · exact cutJ7 x source.row0 source.row1 source.row2 source.row3 source.row4 source.row5 source.row6 source.row9 hlo p
  · exact cutJ7 x source.row0 source.row1 source.row2 source.row3 source.row4 source.row5 source.row6 source.row9 hlo p
  · exact cutJ7 x source.row0 source.row1 source.row2 source.row3 source.row4 source.row5 source.row6 source.row9 hlo p
  · exact cutJ8 x source.row0 source.row1 source.row2 source.row4 source.row5 source.row7 source.row8 source.row9 source.row10 source.row14 source.row15 hlo p h
  · exact cutJ8 x source.row0 source.row1 source.row2 source.row4 source.row5 source.row7 source.row8 source.row9 source.row10 source.row14 source.row15 hlo p h
  · exact cutJ9 x source.row0 source.row1 source.row2 source.row4 source.row5 source.row7 source.row9 source.row10 source.row11 source.row12 source.row15 hlo p h u v
  · exact cutJ8 x source.row0 source.row1 source.row2 source.row4 source.row5 source.row7 source.row8 source.row9 source.row10 source.row14 source.row15 hlo p h
  · exact cutJ10 x source.row0 source.row1 source.row2 source.row4 source.row5 source.row7 source.row8 source.row9 source.row10 source.row14 source.row15 hlo p h u
  · exact cutJ10 x source.row0 source.row1 source.row2 source.row4 source.row5 source.row7 source.row8 source.row9 source.row10 source.row14 source.row15 hlo p h u
  · exact cutJ11 x source.row0 source.row1 source.row2 source.row4 source.row5 source.row7 source.row9 source.row10 source.row11 source.row12 source.row13 source.row15 hlo p h u v
  · exact cutJ12 x source.row0 source.row1 source.row2 source.row4 source.row5 source.row7 source.row8 source.row9 source.row10 source.row11 source.row12 source.row13 source.row15 hlo p h u v
  · exact cutJ13 x source.row0 source.row1 source.row2 source.row4 source.row5 source.row7 source.row8 source.row9 source.row10 source.row14 source.row15 hlo p h
  · exact cutJ13 x source.row0 source.row1 source.row2 source.row4 source.row5 source.row7 source.row8 source.row9 source.row10 source.row14 source.row15 hlo p h
  · exact cutJ14 x source.row0 source.row1 source.row2 source.row4 source.row5 source.row7 source.row9 source.row10 source.row11 source.row12 source.row15 hlo p h u v
  · exact cutJ13 x source.row0 source.row1 source.row2 source.row4 source.row5 source.row7 source.row8 source.row9 source.row10 source.row14 source.row15 hlo p h
  · exact cutJ15 x source.row0 source.row1 source.row2 source.row4 source.row5 source.row7 source.row8 source.row9 source.row10 source.row14 source.row15 hlo p h u
  · exact cutJ15 x source.row0 source.row1 source.row2 source.row4 source.row5 source.row7 source.row8 source.row9 source.row10 source.row14 source.row15 hlo p h u
  · exact cutJ16 x source.row0 source.row1 source.row2 source.row4 source.row5 source.row7 source.row9 source.row10 source.row11 source.row12 source.row13 source.row15 hlo p h u v
  · exact cutJ17 x source.row0 source.row1 source.row2 source.row4 source.row5 source.row7 source.row8 source.row9 source.row10 source.row11 source.row12 source.row13 source.row15 hlo p h u v
  · exact cutJ18 x source.row0 source.row1 source.row2 source.row4 source.row5 source.row7 source.row8 source.row9 source.row10 source.row14 source.row15 hlo p h
  · exact cutJ18 x source.row0 source.row1 source.row2 source.row4 source.row5 source.row7 source.row8 source.row9 source.row10 source.row14 source.row15 hlo p h
  · exact cutJ19 x source.row0 source.row1 source.row2 source.row4 source.row5 source.row7 source.row9 source.row10 source.row11 source.row12 source.row15 hlo p h u v
  · exact cutJ18 x source.row0 source.row1 source.row2 source.row4 source.row5 source.row7 source.row8 source.row9 source.row10 source.row14 source.row15 hlo p h
  · exact cutJ20 x source.row0 source.row1 source.row2 source.row4 source.row5 source.row7 source.row8 source.row9 source.row10 source.row14 source.row15 hlo p h u
  · exact cutJ20 x source.row0 source.row1 source.row2 source.row4 source.row5 source.row7 source.row8 source.row9 source.row10 source.row14 source.row15 hlo p h u
  · exact cutJ21 x source.row0 source.row1 source.row2 source.row4 source.row5 source.row7 source.row9 source.row10 source.row11 source.row12 source.row13 source.row15 hlo p h u v
  · exact cutJ22 x source.row0 source.row1 source.row2 source.row4 source.row5 source.row7 source.row8 source.row9 source.row10 source.row11 source.row12 source.row13 source.row15 hlo p h u v
  · exact cutJ23 x source.row0 source.row1 source.row2 source.row4 source.row5 source.row7 source.row8 source.row9 source.row10 source.row14 source.row15 hlo p h
  · exact cutJ23 x source.row0 source.row1 source.row2 source.row4 source.row5 source.row7 source.row8 source.row9 source.row10 source.row14 source.row15 hlo p h
  · exact cutJ24 x source.row0 source.row1 source.row2 source.row4 source.row5 source.row7 source.row9 source.row10 source.row11 source.row12 source.row15 hlo p h u v
  · exact cutJ23 x source.row0 source.row1 source.row2 source.row4 source.row5 source.row7 source.row8 source.row9 source.row10 source.row14 source.row15 hlo p h
  · exact cutJ25 x source.row0 source.row1 source.row2 source.row4 source.row5 source.row7 source.row8 source.row9 source.row10 source.row14 source.row15 hlo p h u
  · exact cutJ25 x source.row0 source.row1 source.row2 source.row4 source.row5 source.row7 source.row8 source.row9 source.row10 source.row14 source.row15 hlo p h u
  · exact cutJ26 x source.row0 source.row1 source.row2 source.row4 source.row5 source.row7 source.row9 source.row10 source.row11 source.row12 source.row13 source.row15 hlo p h u v
  · exact cutJ27 x source.row0 source.row1 source.row2 source.row4 source.row5 source.row7 source.row8 source.row9 source.row10 source.row11 source.row12 source.row13 source.row15 hlo p h u v
private theorem collapse_tot6418 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x)
    (h3 : Predicate3 x) (h4 : Predicate4 x) (h5 : Predicate5 x) (h6 : Predicate6 x)
    (ht0 : (0 : ℚ) ≤ x 1) (hn1 : (0 : ℚ) ≤ x 5) (hhi : x 2 ≤ (5405000 : ℚ))
    (rows0 : PriceFailure x) :
    (-21541067527994279299652 : ℚ) + 3897828614895838 * x 2 + 10733513081111996 * x 4 +
      5365823801004356 * x 5 - 3415371313416986 * x 6 + 4708424560 * x 7 ≤ 100000000000000 := by
  unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate3 at h3
  unfold Predicate4 at h4; unfold Predicate5 at h5; unfold Predicate6 at h6
  rcases rows0 with p | p | p | p | p | p
  · unfold Predicate16 at p; linarith only [h0, h1, h2, h3, h4, h5, h6, ht0, hn1, hhi, p]
  · unfold Predicate23 at p; linarith only [h0, h1, h2, h3, h4, h5, h6, ht0, hn1, hhi, p]
  · unfold Predicate24 at p; linarith only [p]
  · unfold Predicate25 at p; linarith only [h0, h1, h2, h3, h4, h5, h6, ht0, hn1, hhi, p]
  · unfold Predicate26 at p; linarith only [h0, h1, h2, h3, h4, h5, h6, ht0, hn1, hhi, p]
  · unfold Predicate27 at p; linarith only [h0, h1, h2, h3, h4, h5, h6, ht0, hn1, hhi, p]

private theorem collapse_flat6418 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x)
    (h3 : Predicate3 x) (h4 : Predicate4 x) (h5 : Predicate5 x) (h6 : Predicate6 x)
    (ht0 : (0 : ℚ) ≤ x 1) (hn1 : (0 : ℚ) ≤ x 5) (hhi : x 2 ≤ (5405000 : ℚ))
    (rowsFlat : flatWronskianNative6412.FlatPriceFailure x) :
    (-1344267355510547337433248 : ℚ) + 242555290617959096 * x 2 + 675682675509722052 * x 4 +
      337833658404767960 * x 5 - 28048886042147584 * x 6 + 501951098060 * x 7 ≤ 100000000000000 := by
  unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate3 at h3
  unfold Predicate4 at h4; unfold Predicate5 at h5; unfold Predicate6 at h6
  rcases rowsFlat with p | p | p | p | p | p
  · unfold flatWronskianNative6412.P200 at p; linarith only [h0, h1, h2, h3, h4, h5, h6, ht0, hn1, hhi, p]
  · unfold flatWronskianNative6412.P201 at p; linarith only [h0, h1, h2, h3, h4, h5, h6, ht0, hn1, hhi, p]
  · unfold flatWronskianNative6412.P202 at p; linarith only [p]
  · unfold flatWronskianNative6412.P203 at p; linarith only [h0, h1, h2, h3, h4, h5, h6, ht0, hn1, hhi, p]
  · unfold flatWronskianNative6412.P204 at p; linarith only [h0, h1, h2, h3, h4, h5, h6, ht0, hn1, hhi, p]
  · unfold flatWronskianNative6412.P205 at p; linarith only [h0, h1, h2, h3, h4, h5, h6, ht0, hn1, hhi, p]

private theorem collapse_pt6418 (x : ℕ → ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x)
    (h3 : Predicate3 x) (h4 : Predicate4 x) (h5 : Predicate5 x) (h6 : Predicate6 x)
    (ht0 : (0 : ℚ) ≤ x 1) (hn1 : (0 : ℚ) ≤ x 5) (hhi : x 2 ≤ (5405000 : ℚ))
    (rowsPT : PTPriceFailure6418 x) :
    (-862274824574349064152362 : ℚ) + 155936078864193148 * x 2 + 451097225552130156 * x 4 +
      219301710743598856 * x 5 - 153476047575948336 * x 6 + 571209824360 * x 7 ≤ 100000000000000 := by
  unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate3 at h3
  unfold Predicate4 at h4; unfold Predicate5 at h5; unfold Predicate6 at h6
  rcases rowsPT with p | p | p | p | p | p
  · unfold PT6418_R1 at p; linarith only [h0, h1, h2, h3, h4, h5, h6, ht0, hn1, hhi, p]
  · unfold PT6418_R2 at p; linarith only [h0, h1, h2, h3, h4, h5, h6, ht0, hn1, hhi, p]
  · unfold PT6418_Q1T at p; linarith only [h0, h1, h2, h3, h4, h5, h6, ht0, hn1, hhi, p]
  · unfold PT6418_Q1F at p; linarith only [p]
  · unfold PT6418_Q2T at p; linarith only [h0, h1, h2, h3, h4, h5, h6, ht0, hn1, hhi, p]
  · unfold PT6418_Q2F at p; linarith only [h0, h1, h2, h3, h4, h5, h6, ht0, hn1, hhi, p]

/-- Unconditional `64.18` Native (`WF ≤ 5405000`) closure for `AlphaSmallPower`
using `H16Total` + `H16Flat` + `B6418PTH16Ext (m=16200, reg=280, d=200)`. -/
theorem exclude_rows_pt6418 (x : ℕ → ℚ) (_hx : x 0 = 1) (source : NativeRows x)
    (ht0 : (0 : ℚ) ≤ x 1) (hn1 : (0 : ℚ) ≤ x 5) (hhi : x 2 ≤ (5405000 : ℚ))
    (rows0 : PriceFailure x) (rowsFlat : flatWronskianNative6412.FlatPriceFailure x)
    (rowsPT : PTPriceFailure6418 x)
    (rows1 : CompanionUpper x) (rows2 : PolarUpper x) (rows3 : FirstPlaneUpper x) : False := by
  have thirdOrder := source.thirdOrder
  unfold ThirdOrder at thirdOrder
  have resultant := source.resultant
  unfold Predicate28 at resultant
  have hTot := collapse_tot6418 x source.row0 source.row1 source.row2 source.row3
    source.row4 source.row5 source.row6 ht0 hn1 hhi rows0
  have hFlat := collapse_flat6418 x source.row0 source.row1 source.row2 source.row3
    source.row4 source.row5 source.row6 ht0 hn1 hhi rowsFlat
  have hPT := collapse_pt6418 x source.row0 source.row1 source.row2 source.row3
    source.row4 source.row5 source.row6 ht0 hn1 hhi rowsPT
  have h0 := source.row0; have h1 := source.row1; have h2 := source.row2; have h3 := source.row3
  have h4 := source.row4; have h5 := source.row5; have h6 := source.row6; have h7 := source.row7
  have h8 := source.row8; have h9 := source.row9; have h10 := source.row10; have h11 := source.row11
  have h12 := source.row12; have h13 := source.row13; have h14 := source.row14; have h15 := source.row15
  unfold Predicate0 at h0; unfold Predicate1 at h1; unfold Predicate2 at h2; unfold Predicate3 at h3
  unfold Predicate4 at h4; unfold Predicate5 at h5; unfold Predicate6 at h6; unfold Predicate7 at h7
  unfold Predicate8 at h8; unfold Predicate9 at h9; unfold Predicate10 at h10; unfold Predicate11 at h11
  unfold Predicate12 at h12; unfold Predicate13 at h13; unfold Predicate14 at h14; unfold Predicate15 at h15
  unfold CompanionUpper Predicate17 Predicate22 at rows1
  unfold PolarUpper Predicate18 Predicate21 at rows2
  unfold FirstPlaneUpper Predicate19 Predicate20 at rows3
  rcases rows1 with c | c <;> rcases rows2 with p | p <;> rcases rows3 with f | f <;>
    linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
      ht0, hn1, hhi, hTot, hFlat, hPT, c, p, f, resultant, thirdOrder]
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.alphaSmallPower
