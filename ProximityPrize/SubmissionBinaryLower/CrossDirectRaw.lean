import ProximityPrize.SubmissionBinaryLower.BetaKernel_j0_0_0
set_option Elab.async false
set_option maxRecDepth 6200
set_option maxHeartbeats 4000000
namespace ProximityPrize.SubmissionBinaryLower.B6412DirectRaw
def Predicate0 (x : ℕ → ℚ) : Prop := ((x 4) ≥ (0 : ℚ))
def Predicate1 (x : ℕ → ℚ) : Prop := ((x 5) ≥ (0 : ℚ))
def Predicate2 (x : ℕ → ℚ) : Prop := ((x 6) ≥ (0 : ℚ))
def Predicate3 (x : ℕ → ℚ) : Prop := ((x 7) ≥ (0 : ℚ))
def Predicate4 (x : ℕ → ℚ) : Prop := (((x 7) + ((3 : ℚ) * (x 6))) ≤ (59538 : ℚ))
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
def Predicate16 (x : ℕ → ℚ) : Prop := ((x 20) = ((x 18) + ((2 : ℚ) * (x 16))))
def Predicate17 (x : ℕ → ℚ) : Prop := ((((524288 : ℚ) + (x 15) + (x 16)) - ((x 11) / (2 : ℚ))) ≤ (x 22))
def Predicate18 (x : ℕ → ℚ) : Prop := ((((3 : ℚ) * (((1048576 : ℚ) + (x 13)) - (x 11))) + ((18 : ℚ) * (x 22))) ≤ (((18 : ℚ) * (x 10)) + ((4 : ℚ) * (x 8)) + ((6 : ℚ) * (x 18)) + ((60 : ℚ) * (x 3)) + ((-72 : ℚ) * (x 6))))
def Predicate19 (x : ℕ → ℚ) : Prop := ((((((208041319 : ℚ) + ((-(160 : ℚ)) * (x 4))) + ((-(160 : ℚ)) * (x 5))) + ((1940 : ℚ) * (x 6))) + ((-(160 : ℚ)) * (x 7))) < (0 : ℚ))
def Predicate20 (x : ℕ → ℚ) : Prop := ((x 11) ≤ ((x 13) + (x 1) + (-4 : ℚ)))
def Predicate21 (x : ℕ → ℚ) : Prop := (((4 : ℚ) * (x 21)) ≤ ((x 1) - (x 8) - (4 : ℚ)))
def Predicate22 (x : ℕ → ℚ) : Prop := ((x 11) ≤ (x 10))
def Predicate23 (x : ℕ → ℚ) : Prop := ((((x 8) + (x 14) + (x 20)) - (x 15) - (x 16)) ≤ (((x 1) / (2 : ℚ)) - (1 : ℚ)))
def Predicate24 (x : ℕ → ℚ) : Prop := ((((x 8) + (x 14) + (x 20)) - (x 15) - (x 16)) ≤ (((((x 8) + (x 1)) - (x 13)) / (2 : ℚ)) - ((x 12) / (4 : ℚ)) - ((7 : ℚ) / (4 : ℚ))))
def Predicate25 (x : ℕ → ℚ) : Prop := ((x 11) ≤ (((2 : ℚ) * (x 8)) + ((4 : ℚ) * (x 14))))
def Predicate26 (x : ℕ → ℚ) : Prop := (((4 : ℚ) * (x 21)) ≤ (((4 : ℚ) * (x 12)) - (4 : ℚ)))
def Predicate27 (x : ℕ → ℚ) : Prop := (((4 : ℚ) * (x 21)) ≤ ((x 9) + (-(x 8)) + ((2 : ℚ) * (x 12)) + (-2 : ℚ)))
def Predicate28 (x : ℕ → ℚ) : Prop := ((x 11) ≤ (((2 : ℚ) * (x 13)) + ((2 : ℚ) * (x 12)) + (-2 : ℚ)))
def Predicate29 (x : ℕ → ℚ) : Prop := (((((((213284194 : ℚ) + ((-(1 : ℚ)) * (x 2))) + ((-(160 : ℚ)) * (x 4))) + ((-(160 : ℚ)) * (x 5))) + ((1940 : ℚ) * (x 6))) + ((-(160 : ℚ)) * (x 7))) < (0 : ℚ))
def Predicate30 (x : ℕ → ℚ) : Prop := (((((((-(23913956653256455561652 : ℚ)) + ((4330922814895838 : ℚ) * (x 2))) + ((11926129281111996 : ℚ) * (x 4))) + ((5962028001004356 : ℚ) * (x 5))) + ((-(3794857713416986 : ℚ)) * (x 6))) + ((4708424560 : ℚ) * (x 7))) ≤ (0 : ℚ))
def Predicate31 (x : ℕ → ℚ) : Prop := (((((((-(23913924207472592325738 : ℚ)) + ((4330922377470696 : ℚ) * (x 2))) + ((11926132470788754 : ℚ) * (x 4))) + ((5962031793057234 : ℚ) * (x 5))) + ((-(3794681763687052 : ℚ)) * (x 6))) + ((9102643680 : ℚ) * (x 7))) ≤ (0 : ℚ))
def Predicate32 (x : ℕ → ℚ) : Prop := (((((((-(47827913282598910807270 : ℚ)) + ((8661845625460734 : ℚ) * (x 2))) + ((23852258550297830 : ℚ) * (x 4))) + ((11924055996046670 : ℚ) * (x 5))) + ((-(7589715423039108 : ℚ)) * (x 6))) + ((9416849120 : ℚ) * (x 7))) ≤ (0 : ℚ))
def Predicate33 (x : ℕ → ℚ) : Prop := (((((((-(47827848391031184335442 : ℚ)) + ((8661844750610450 : ℚ) * (x 2))) + ((23852264929651346 : ℚ) * (x 4))) + ((11924063580152426 : ℚ) * (x 5))) + ((-(7589363523579240 : ℚ)) * (x 6))) + ((18205287360 : ℚ) * (x 7))) ≤ (0 : ℚ))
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
  row18 : Predicate18 x
def PriceFailure (x : ℕ → ℚ) : Prop := Predicate19 x ∨ Predicate29 x ∨ Predicate30 x ∨ Predicate31 x ∨ Predicate32 x ∨ Predicate33 x
def CompanionUpper (x : ℕ → ℚ) : Prop := Predicate20 x ∨ Predicate28 x
def FourthUpper (x : ℕ → ℚ) : Prop := Predicate21 x ∨ Predicate26 x ∨ Predicate27 x
def PolarUpper (x : ℕ → ℚ) : Prop := Predicate22 x ∨ Predicate25 x
def SecondPlaneUpper (x : ℕ → ℚ) : Prop := Predicate23 x ∨ Predicate24 x
end ProximityPrize.SubmissionBinaryLower.B6412DirectRaw
