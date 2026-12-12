import ProximityPrize.SubmissionBinaryLower.H16JointFailure6412
import ProximityPrize.SubmissionBinaryLower.BetaKernel_j0_0_0
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 2400000
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.alphaDiscriminantJoint6412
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
def Predicate14 (x : ℕ → ℚ) : Prop := (((2 : ℚ) * (x 17)) ≤ (((x 8) + (x 9)) - (x 15) - (1 : ℚ)))
def Predicate15 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 18)) + (1 : ℚ)) ≤ (x 15))
def Predicate16 (x : ℕ → ℚ) : Prop := (((4 : ℚ) * (x 19)) ≤ ((x 15) + ((2 : ℚ) * (x 18))))
def Predicate17 (x : ℕ → ℚ) : Prop := ((x 14) ≥ ((524288 : ℚ) - (x 10) - ((3 : ℚ) * (x 3))))
def Predicate18 (x : ℕ → ℚ) : Prop := (((5 : ℚ) * ((1048576 : ℚ) + (x 13))) ≤ (((5 : ℚ) * (x 11)) + ((5 : ℚ) * (x 10)) + ((4 : ℚ) * (x 17)) + ((2 : ℚ) * (x 19)) + (x 15) + ((23 : ℚ) * (x 3)) + ((-21 : ℚ) * (x 6))))
def Predicate19 (x : ℕ → ℚ) : Prop := ((((((117846327 : ℚ) + ((-(472 : ℚ)) * (x 4))) + ((-(472 : ℚ)) * (x 5))) + ((8728 : ℚ) * (x 6))) + ((-(472 : ℚ)) * (x 7))) < (0 : ℚ))
def Predicate20 (x : ℕ → ℚ) : Prop := ((x 11) ≤ ((x 13) + (x 1) + (-4 : ℚ)))
def Predicate21 (x : ℕ → ℚ) : Prop := ((x 11) ≤ (x 10))
def Predicate22 (x : ℕ → ℚ) : Prop := (((x 17) + (x 14)) ≤ ((x 16) + ((x 1) / (2 : ℚ)) + (-(2 : ℚ))))
def Predicate23 (x : ℕ → ℚ) : Prop := (((x 17) + (x 14)) ≤ ((x 16) + ((((x 9) + (x 1)) - (x 13)) / (2 : ℚ)) + (-((x 12) / (4 : ℚ))) + (-((7 : ℚ) / (4 : ℚ)))))
def Predicate24 (x : ℕ → ℚ) : Prop := ((x 11) ≤ (((2 : ℚ) * (x 8)) + ((4 : ℚ) * (x 14))))
def Predicate25 (x : ℕ → ℚ) : Prop := ((x 11) ≤ (((2 : ℚ) * (x 13)) + ((2 : ℚ) * (x 12)) + (-2 : ℚ)))
def Predicate26 (x : ℕ → ℚ) : Prop := (((((((123089202 : ℚ) + ((-(1 : ℚ)) * (x 2))) + ((-(472 : ℚ)) * (x 4))) + ((-(472 : ℚ)) * (x 5))) + ((8728 : ℚ) * (x 6))) + ((-(472 : ℚ)) * (x 7))) < (0 : ℚ))
def Predicate27 (x : ℕ → ℚ) : Prop := (((((((-(589157446143325534732048 : ℚ)) + ((106735260765475758 : ℚ) * (x 2))) + ((290255365658012376 : ℚ) * (x 4))) + ((145122188853928496 : ℚ) * (x 5))) + ((-(109631323249501224 : ℚ)) * (x 6))) + ((337035478660 : ℚ) * (x 7))) ≤ (0 : ℚ))
def Predicate28 (x : ℕ → ℚ) : Prop := (((((((-(589152113149454538870538 : ℚ)) + ((106735248720216162 : ℚ) * (x 2))) + ((290255810499397122 : ℚ) * (x 4))) + ((145122650073735034 : ℚ) * (x 5))) + ((-(109608860742344264 : ℚ)) * (x 6))) + ((814632428936 : ℚ) * (x 7))) ≤ (0 : ℚ))
def Predicate29 (x : ℕ → ℚ) : Prop := (((((((-(1178314891628366431785758 : ℚ)) + ((213470521411691520 : ℚ) * (x 2))) + ((580510730991712222 : ℚ) * (x 4))) + ((290244377545707054 : ℚ) * (x 5))) + ((-(219262646376507964 : ℚ)) * (x 6))) + ((674070957320 : ℚ) * (x 7))) ≤ (0 : ℚ))
def Predicate30 (x : ℕ → ℚ) : Prop := (((((((-(1178304225640624440062738 : ℚ)) + ((213470497321172328 : ℚ) * (x 2))) + ((580511620674481714 : ℚ) * (x 4))) + ((290245299985320130 : ℚ) * (x 5))) + ((-(219217721362194044 : ℚ)) * (x 6))) + ((1629264857872 : ℚ) * (x 7))) ≤ (0 : ℚ))
def Predicate100 (x : ℕ → ℚ) : Prop := (((1048576 : ℚ) + (x 13)) ≤ ((x 11) + (x 10) + ((3 : ℚ) * (x 19)) + ((7 : ℚ) * (x 3)) - ((4 : ℚ) * (x 6))))
def Predicate101 (x : ℕ → ℚ) : Prop := (((5 : ℚ) * ((1048576 : ℚ) + (x 13))) ≤ (((5 : ℚ) * (x 11)) + ((5 : ℚ) * (x 10)) + ((4 : ℚ) * (x 17)) + ((3 : ℚ) * (x 19)) + ((23 : ℚ) * (x 3)) - ((24 : ℚ) * (x 6))))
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
  row100 : Predicate100 x
  row101 : Predicate101 x
def PriceFailure (x : ℕ → ℚ) : Prop := Predicate19 x ∨ Predicate26 x ∨ Predicate27 x ∨ Predicate28 x ∨ Predicate29 x ∨ Predicate30 x
def CompanionUpper (x : ℕ → ℚ) : Prop := Predicate20 x ∨ Predicate25 x
def PolarUpper (x : ℕ → ℚ) : Prop := Predicate21 x ∨ Predicate24 x
def FirstPlaneUpper (x : ℕ → ℚ) : Prop := Predicate22 x ∨ Predicate23 x
private theorem cut0 (x : ℕ→ℚ) (h2 : Predicate2 x) (h4 : Predicate4 x) (h6 : Predicate6 x) (h7 : Predicate7 x) (h8 : Predicate8 x) (h9 : Predicate9 x) (h10 : Predicate10 x) (h11 : Predicate11 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h16 : Predicate16 x) (h18 : Predicate18 x) (h19 : Predicate19 x) (h20 : Predicate20 x) : False := by
  unfold Predicate2 at h2
  unfold Predicate4 at h4
  unfold Predicate6 at h6
  unfold Predicate7 at h7
  unfold Predicate8 at h8
  unfold Predicate9 at h9
  unfold Predicate10 at h10
  unfold Predicate11 at h11
  unfold Predicate14 at h14
  unfold Predicate15 at h15
  unfold Predicate16 at h16
  unfold Predicate18 at h18
  unfold Predicate19 at h19
  unfold Predicate20 at h20
  linarith only [h2, h4, h6, h7, h8, h9, h10, h11, h14, h15, h16, h18, h19, h20]
private theorem cut1 (x : ℕ→ℚ) (h2 : Predicate2 x) (h4 : Predicate4 x) (h6 : Predicate6 x) (h7 : Predicate7 x) (h8 : Predicate8 x) (h9 : Predicate9 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h16 : Predicate16 x) (h18 : Predicate18 x) (h19 : Predicate19 x) (h21 : Predicate21 x) (h25 : Predicate25 x) : False := by
  unfold Predicate2 at h2
  unfold Predicate4 at h4
  unfold Predicate6 at h6
  unfold Predicate7 at h7
  unfold Predicate8 at h8
  unfold Predicate9 at h9
  unfold Predicate11 at h11
  unfold Predicate12 at h12
  unfold Predicate14 at h14
  unfold Predicate15 at h15
  unfold Predicate16 at h16
  unfold Predicate18 at h18
  unfold Predicate19 at h19
  unfold Predicate21 at h21
  unfold Predicate25 at h25
  linarith only [h2, h4, h6, h7, h8, h9, h11, h12, h14, h15, h16, h18, h19, h21, h25]
private theorem cut2 (x : ℕ→ℚ) (h2 : Predicate2 x) (h4 : Predicate4 x) (h6 : Predicate6 x) (h7 : Predicate7 x) (h8 : Predicate8 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h13 : Predicate13 x) (h15 : Predicate15 x) (h16 : Predicate16 x) (h17 : Predicate17 x) (h18 : Predicate18 x) (h19 : Predicate19 x) (h22 : Predicate22 x) (h24 : Predicate24 x) (h25 : Predicate25 x) : False := by
  unfold Predicate2 at h2
  unfold Predicate4 at h4
  unfold Predicate6 at h6
  unfold Predicate7 at h7
  unfold Predicate8 at h8
  unfold Predicate11 at h11
  unfold Predicate12 at h12
  unfold Predicate13 at h13
  unfold Predicate15 at h15
  unfold Predicate16 at h16
  unfold Predicate17 at h17
  unfold Predicate18 at h18
  unfold Predicate19 at h19
  unfold Predicate22 at h22
  unfold Predicate24 at h24
  unfold Predicate25 at h25
  linarith only [h2, h4, h6, h7, h8, h11, h12, h13, h15, h16, h17, h18, h19, h22, h24, h25]
private theorem cut3 (x : ℕ→ℚ) (h2 : Predicate2 x) (h4 : Predicate4 x) (h6 : Predicate6 x) (h7 : Predicate7 x) (h8 : Predicate8 x) (h9 : Predicate9 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h13 : Predicate13 x) (h15 : Predicate15 x) (h16 : Predicate16 x) (h17 : Predicate17 x) (h18 : Predicate18 x) (h19 : Predicate19 x) (h23 : Predicate23 x) (h24 : Predicate24 x) (h25 : Predicate25 x) : False := by
  unfold Predicate2 at h2
  unfold Predicate4 at h4
  unfold Predicate6 at h6
  unfold Predicate7 at h7
  unfold Predicate8 at h8
  unfold Predicate9 at h9
  unfold Predicate11 at h11
  unfold Predicate12 at h12
  unfold Predicate13 at h13
  unfold Predicate15 at h15
  unfold Predicate16 at h16
  unfold Predicate17 at h17
  unfold Predicate18 at h18
  unfold Predicate19 at h19
  unfold Predicate23 at h23
  unfold Predicate24 at h24
  unfold Predicate25 at h25
  linarith only [h2, h4, h6, h7, h8, h9, h11, h12, h13, h15, h16, h17, h18, h19, h23, h24, h25]
private theorem cut4 (x : ℕ→ℚ) (h2 : Predicate2 x) (h4 : Predicate4 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h7 : Predicate7 x) (h8 : Predicate8 x) (h9 : Predicate9 x) (h10 : Predicate10 x) (h11 : Predicate11 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h16 : Predicate16 x) (h18 : Predicate18 x) (h20 : Predicate20 x) (h26 : Predicate26 x) : False := by
  unfold Predicate2 at h2
  unfold Predicate4 at h4
  unfold Predicate5 at h5
  unfold Predicate6 at h6
  unfold Predicate7 at h7
  unfold Predicate8 at h8
  unfold Predicate9 at h9
  unfold Predicate10 at h10
  unfold Predicate11 at h11
  unfold Predicate14 at h14
  unfold Predicate15 at h15
  unfold Predicate16 at h16
  unfold Predicate18 at h18
  unfold Predicate20 at h20
  unfold Predicate26 at h26
  linarith only [h2, h4, h5, h6, h7, h8, h9, h10, h11, h14, h15, h16, h18, h20, h26]
private theorem cut5 (x : ℕ→ℚ) (h2 : Predicate2 x) (h4 : Predicate4 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h7 : Predicate7 x) (h8 : Predicate8 x) (h9 : Predicate9 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h16 : Predicate16 x) (h18 : Predicate18 x) (h21 : Predicate21 x) (h25 : Predicate25 x) (h26 : Predicate26 x) : False := by
  unfold Predicate2 at h2
  unfold Predicate4 at h4
  unfold Predicate5 at h5
  unfold Predicate6 at h6
  unfold Predicate7 at h7
  unfold Predicate8 at h8
  unfold Predicate9 at h9
  unfold Predicate11 at h11
  unfold Predicate12 at h12
  unfold Predicate14 at h14
  unfold Predicate15 at h15
  unfold Predicate16 at h16
  unfold Predicate18 at h18
  unfold Predicate21 at h21
  unfold Predicate25 at h25
  unfold Predicate26 at h26
  linarith only [h2, h4, h5, h6, h7, h8, h9, h11, h12, h14, h15, h16, h18, h21, h25, h26]
private theorem cut6 (x : ℕ→ℚ) (h2 : Predicate2 x) (h4 : Predicate4 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h7 : Predicate7 x) (h8 : Predicate8 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h13 : Predicate13 x) (h15 : Predicate15 x) (h16 : Predicate16 x) (h17 : Predicate17 x) (h18 : Predicate18 x) (h22 : Predicate22 x) (h24 : Predicate24 x) (h25 : Predicate25 x) (h26 : Predicate26 x) : False := by
  unfold Predicate2 at h2
  unfold Predicate4 at h4
  unfold Predicate5 at h5
  unfold Predicate6 at h6
  unfold Predicate7 at h7
  unfold Predicate8 at h8
  unfold Predicate11 at h11
  unfold Predicate12 at h12
  unfold Predicate13 at h13
  unfold Predicate15 at h15
  unfold Predicate16 at h16
  unfold Predicate17 at h17
  unfold Predicate18 at h18
  unfold Predicate22 at h22
  unfold Predicate24 at h24
  unfold Predicate25 at h25
  unfold Predicate26 at h26
  linarith only [h2, h4, h5, h6, h7, h8, h11, h12, h13, h15, h16, h17, h18, h22, h24, h25, h26]
private theorem cut7 (x : ℕ→ℚ) (h2 : Predicate2 x) (h4 : Predicate4 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h7 : Predicate7 x) (h8 : Predicate8 x) (h9 : Predicate9 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h13 : Predicate13 x) (h15 : Predicate15 x) (h16 : Predicate16 x) (h17 : Predicate17 x) (h18 : Predicate18 x) (h23 : Predicate23 x) (h24 : Predicate24 x) (h25 : Predicate25 x) (h26 : Predicate26 x) : False := by
  unfold Predicate2 at h2
  unfold Predicate4 at h4
  unfold Predicate5 at h5
  unfold Predicate6 at h6
  unfold Predicate7 at h7
  unfold Predicate8 at h8
  unfold Predicate9 at h9
  unfold Predicate11 at h11
  unfold Predicate12 at h12
  unfold Predicate13 at h13
  unfold Predicate15 at h15
  unfold Predicate16 at h16
  unfold Predicate17 at h17
  unfold Predicate18 at h18
  unfold Predicate23 at h23
  unfold Predicate24 at h24
  unfold Predicate25 at h25
  unfold Predicate26 at h26
  linarith only [h2, h4, h5, h6, h7, h8, h9, h11, h12, h13, h15, h16, h17, h18, h23, h24, h25, h26]
private theorem cut8 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate3 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h8 : Predicate8 x) (h9 : Predicate9 x) (h10 : Predicate10 x) (h11 : Predicate11 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h16 : Predicate16 x) (h20 : Predicate20 x) (h27 : Predicate27 x) (h100 : Predicate100 x) (h101 : Predicate101 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate1 at h1
  unfold Predicate2 at h2
  unfold Predicate3 at h3
  unfold Predicate5 at h5
  unfold Predicate6 at h6
  unfold Predicate8 at h8
  unfold Predicate9 at h9
  unfold Predicate10 at h10
  unfold Predicate11 at h11
  unfold Predicate14 at h14
  unfold Predicate15 at h15
  unfold Predicate16 at h16
  unfold Predicate20 at h20
  unfold Predicate27 at h27
  unfold Predicate100 at h100
  unfold Predicate101 at h101
  linarith only [h0, h1, h2, h3, h5, h6, h8, h9, h10, h11, h14, h15, h16, h20, h27, h100, h101]
private theorem cut9 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate3 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h8 : Predicate8 x) (h9 : Predicate9 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h16 : Predicate16 x) (h21 : Predicate21 x) (h25 : Predicate25 x) (h27 : Predicate27 x) (h100 : Predicate100 x) (h101 : Predicate101 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate1 at h1
  unfold Predicate2 at h2
  unfold Predicate3 at h3
  unfold Predicate5 at h5
  unfold Predicate6 at h6
  unfold Predicate8 at h8
  unfold Predicate9 at h9
  unfold Predicate11 at h11
  unfold Predicate12 at h12
  unfold Predicate14 at h14
  unfold Predicate15 at h15
  unfold Predicate16 at h16
  unfold Predicate21 at h21
  unfold Predicate25 at h25
  unfold Predicate27 at h27
  unfold Predicate100 at h100
  unfold Predicate101 at h101
  linarith only [h0, h1, h2, h3, h5, h6, h8, h9, h11, h12, h14, h15, h16, h21, h25, h27, h100, h101]
private theorem cut10 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate3 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h8 : Predicate8 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h13 : Predicate13 x) (h15 : Predicate15 x) (h16 : Predicate16 x) (h17 : Predicate17 x) (h22 : Predicate22 x) (h24 : Predicate24 x) (h25 : Predicate25 x) (h27 : Predicate27 x) (h100 : Predicate100 x) (h101 : Predicate101 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate1 at h1
  unfold Predicate2 at h2
  unfold Predicate3 at h3
  unfold Predicate5 at h5
  unfold Predicate6 at h6
  unfold Predicate8 at h8
  unfold Predicate11 at h11
  unfold Predicate12 at h12
  unfold Predicate13 at h13
  unfold Predicate15 at h15
  unfold Predicate16 at h16
  unfold Predicate17 at h17
  unfold Predicate22 at h22
  unfold Predicate24 at h24
  unfold Predicate25 at h25
  unfold Predicate27 at h27
  unfold Predicate100 at h100
  unfold Predicate101 at h101
  linarith only [h0, h1, h2, h3, h5, h6, h8, h11, h12, h13, h15, h16, h17, h22, h24, h25, h27, h100, h101]
private theorem cut11 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate3 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h8 : Predicate8 x) (h9 : Predicate9 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h13 : Predicate13 x) (h15 : Predicate15 x) (h16 : Predicate16 x) (h17 : Predicate17 x) (h23 : Predicate23 x) (h24 : Predicate24 x) (h25 : Predicate25 x) (h27 : Predicate27 x) (h100 : Predicate100 x) (h101 : Predicate101 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate1 at h1
  unfold Predicate2 at h2
  unfold Predicate3 at h3
  unfold Predicate5 at h5
  unfold Predicate6 at h6
  unfold Predicate8 at h8
  unfold Predicate9 at h9
  unfold Predicate11 at h11
  unfold Predicate12 at h12
  unfold Predicate13 at h13
  unfold Predicate15 at h15
  unfold Predicate16 at h16
  unfold Predicate17 at h17
  unfold Predicate23 at h23
  unfold Predicate24 at h24
  unfold Predicate25 at h25
  unfold Predicate27 at h27
  unfold Predicate100 at h100
  unfold Predicate101 at h101
  linarith only [h0, h1, h2, h3, h5, h6, h8, h9, h11, h12, h13, h15, h16, h17, h23, h24, h25, h27, h100, h101]
private theorem cut12 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate3 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h8 : Predicate8 x) (h9 : Predicate9 x) (h10 : Predicate10 x) (h11 : Predicate11 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h16 : Predicate16 x) (h20 : Predicate20 x) (h28 : Predicate28 x) (h100 : Predicate100 x) (h101 : Predicate101 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate1 at h1
  unfold Predicate2 at h2
  unfold Predicate3 at h3
  unfold Predicate5 at h5
  unfold Predicate6 at h6
  unfold Predicate8 at h8
  unfold Predicate9 at h9
  unfold Predicate10 at h10
  unfold Predicate11 at h11
  unfold Predicate14 at h14
  unfold Predicate15 at h15
  unfold Predicate16 at h16
  unfold Predicate20 at h20
  unfold Predicate28 at h28
  unfold Predicate100 at h100
  unfold Predicate101 at h101
  linarith only [h0, h1, h2, h3, h5, h6, h8, h9, h10, h11, h14, h15, h16, h20, h28, h100, h101]
private theorem cut13 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate3 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h8 : Predicate8 x) (h9 : Predicate9 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h16 : Predicate16 x) (h21 : Predicate21 x) (h25 : Predicate25 x) (h28 : Predicate28 x) (h100 : Predicate100 x) (h101 : Predicate101 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate1 at h1
  unfold Predicate2 at h2
  unfold Predicate3 at h3
  unfold Predicate5 at h5
  unfold Predicate6 at h6
  unfold Predicate8 at h8
  unfold Predicate9 at h9
  unfold Predicate11 at h11
  unfold Predicate12 at h12
  unfold Predicate14 at h14
  unfold Predicate15 at h15
  unfold Predicate16 at h16
  unfold Predicate21 at h21
  unfold Predicate25 at h25
  unfold Predicate28 at h28
  unfold Predicate100 at h100
  unfold Predicate101 at h101
  linarith only [h0, h1, h2, h3, h5, h6, h8, h9, h11, h12, h14, h15, h16, h21, h25, h28, h100, h101]
private theorem cut14 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate3 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h8 : Predicate8 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h13 : Predicate13 x) (h15 : Predicate15 x) (h16 : Predicate16 x) (h17 : Predicate17 x) (h22 : Predicate22 x) (h24 : Predicate24 x) (h25 : Predicate25 x) (h28 : Predicate28 x) (h100 : Predicate100 x) (h101 : Predicate101 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate1 at h1
  unfold Predicate2 at h2
  unfold Predicate3 at h3
  unfold Predicate5 at h5
  unfold Predicate6 at h6
  unfold Predicate8 at h8
  unfold Predicate11 at h11
  unfold Predicate12 at h12
  unfold Predicate13 at h13
  unfold Predicate15 at h15
  unfold Predicate16 at h16
  unfold Predicate17 at h17
  unfold Predicate22 at h22
  unfold Predicate24 at h24
  unfold Predicate25 at h25
  unfold Predicate28 at h28
  unfold Predicate100 at h100
  unfold Predicate101 at h101
  linarith only [h0, h1, h2, h3, h5, h6, h8, h11, h12, h13, h15, h16, h17, h22, h24, h25, h28, h100, h101]
private theorem cut15 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate3 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h8 : Predicate8 x) (h9 : Predicate9 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h13 : Predicate13 x) (h15 : Predicate15 x) (h16 : Predicate16 x) (h17 : Predicate17 x) (h23 : Predicate23 x) (h24 : Predicate24 x) (h25 : Predicate25 x) (h28 : Predicate28 x) (h100 : Predicate100 x) (h101 : Predicate101 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate1 at h1
  unfold Predicate2 at h2
  unfold Predicate3 at h3
  unfold Predicate5 at h5
  unfold Predicate6 at h6
  unfold Predicate8 at h8
  unfold Predicate9 at h9
  unfold Predicate11 at h11
  unfold Predicate12 at h12
  unfold Predicate13 at h13
  unfold Predicate15 at h15
  unfold Predicate16 at h16
  unfold Predicate17 at h17
  unfold Predicate23 at h23
  unfold Predicate24 at h24
  unfold Predicate25 at h25
  unfold Predicate28 at h28
  unfold Predicate100 at h100
  unfold Predicate101 at h101
  linarith only [h0, h1, h2, h3, h5, h6, h8, h9, h11, h12, h13, h15, h16, h17, h23, h24, h25, h28, h100, h101]
private theorem cut16 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate3 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h8 : Predicate8 x) (h9 : Predicate9 x) (h10 : Predicate10 x) (h11 : Predicate11 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h16 : Predicate16 x) (h20 : Predicate20 x) (h29 : Predicate29 x) (h100 : Predicate100 x) (h101 : Predicate101 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate1 at h1
  unfold Predicate2 at h2
  unfold Predicate3 at h3
  unfold Predicate5 at h5
  unfold Predicate6 at h6
  unfold Predicate8 at h8
  unfold Predicate9 at h9
  unfold Predicate10 at h10
  unfold Predicate11 at h11
  unfold Predicate14 at h14
  unfold Predicate15 at h15
  unfold Predicate16 at h16
  unfold Predicate20 at h20
  unfold Predicate29 at h29
  unfold Predicate100 at h100
  unfold Predicate101 at h101
  linarith only [h0, h1, h2, h3, h5, h6, h8, h9, h10, h11, h14, h15, h16, h20, h29, h100, h101]
private theorem cut17 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate3 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h8 : Predicate8 x) (h9 : Predicate9 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h16 : Predicate16 x) (h21 : Predicate21 x) (h25 : Predicate25 x) (h29 : Predicate29 x) (h100 : Predicate100 x) (h101 : Predicate101 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate1 at h1
  unfold Predicate2 at h2
  unfold Predicate3 at h3
  unfold Predicate5 at h5
  unfold Predicate6 at h6
  unfold Predicate8 at h8
  unfold Predicate9 at h9
  unfold Predicate11 at h11
  unfold Predicate12 at h12
  unfold Predicate14 at h14
  unfold Predicate15 at h15
  unfold Predicate16 at h16
  unfold Predicate21 at h21
  unfold Predicate25 at h25
  unfold Predicate29 at h29
  unfold Predicate100 at h100
  unfold Predicate101 at h101
  linarith only [h0, h1, h2, h3, h5, h6, h8, h9, h11, h12, h14, h15, h16, h21, h25, h29, h100, h101]
private theorem cut18 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate3 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h8 : Predicate8 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h13 : Predicate13 x) (h15 : Predicate15 x) (h16 : Predicate16 x) (h17 : Predicate17 x) (h22 : Predicate22 x) (h24 : Predicate24 x) (h25 : Predicate25 x) (h29 : Predicate29 x) (h100 : Predicate100 x) (h101 : Predicate101 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate1 at h1
  unfold Predicate2 at h2
  unfold Predicate3 at h3
  unfold Predicate5 at h5
  unfold Predicate6 at h6
  unfold Predicate8 at h8
  unfold Predicate11 at h11
  unfold Predicate12 at h12
  unfold Predicate13 at h13
  unfold Predicate15 at h15
  unfold Predicate16 at h16
  unfold Predicate17 at h17
  unfold Predicate22 at h22
  unfold Predicate24 at h24
  unfold Predicate25 at h25
  unfold Predicate29 at h29
  unfold Predicate100 at h100
  unfold Predicate101 at h101
  linarith only [h0, h1, h2, h3, h5, h6, h8, h11, h12, h13, h15, h16, h17, h22, h24, h25, h29, h100, h101]
private theorem cut19 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate3 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h8 : Predicate8 x) (h9 : Predicate9 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h13 : Predicate13 x) (h15 : Predicate15 x) (h16 : Predicate16 x) (h17 : Predicate17 x) (h23 : Predicate23 x) (h24 : Predicate24 x) (h25 : Predicate25 x) (h29 : Predicate29 x) (h100 : Predicate100 x) (h101 : Predicate101 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate1 at h1
  unfold Predicate2 at h2
  unfold Predicate3 at h3
  unfold Predicate5 at h5
  unfold Predicate6 at h6
  unfold Predicate8 at h8
  unfold Predicate9 at h9
  unfold Predicate11 at h11
  unfold Predicate12 at h12
  unfold Predicate13 at h13
  unfold Predicate15 at h15
  unfold Predicate16 at h16
  unfold Predicate17 at h17
  unfold Predicate23 at h23
  unfold Predicate24 at h24
  unfold Predicate25 at h25
  unfold Predicate29 at h29
  unfold Predicate100 at h100
  unfold Predicate101 at h101
  linarith only [h0, h1, h2, h3, h5, h6, h8, h9, h11, h12, h13, h15, h16, h17, h23, h24, h25, h29, h100, h101]
private theorem cut20 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate3 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h8 : Predicate8 x) (h9 : Predicate9 x) (h10 : Predicate10 x) (h11 : Predicate11 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h16 : Predicate16 x) (h20 : Predicate20 x) (h30 : Predicate30 x) (h100 : Predicate100 x) (h101 : Predicate101 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate1 at h1
  unfold Predicate2 at h2
  unfold Predicate3 at h3
  unfold Predicate5 at h5
  unfold Predicate6 at h6
  unfold Predicate8 at h8
  unfold Predicate9 at h9
  unfold Predicate10 at h10
  unfold Predicate11 at h11
  unfold Predicate14 at h14
  unfold Predicate15 at h15
  unfold Predicate16 at h16
  unfold Predicate20 at h20
  unfold Predicate30 at h30
  unfold Predicate100 at h100
  unfold Predicate101 at h101
  linarith only [h0, h1, h2, h3, h5, h6, h8, h9, h10, h11, h14, h15, h16, h20, h30, h100, h101]
private theorem cut21 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate3 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h8 : Predicate8 x) (h9 : Predicate9 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h14 : Predicate14 x) (h15 : Predicate15 x) (h16 : Predicate16 x) (h21 : Predicate21 x) (h25 : Predicate25 x) (h30 : Predicate30 x) (h100 : Predicate100 x) (h101 : Predicate101 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate1 at h1
  unfold Predicate2 at h2
  unfold Predicate3 at h3
  unfold Predicate5 at h5
  unfold Predicate6 at h6
  unfold Predicate8 at h8
  unfold Predicate9 at h9
  unfold Predicate11 at h11
  unfold Predicate12 at h12
  unfold Predicate14 at h14
  unfold Predicate15 at h15
  unfold Predicate16 at h16
  unfold Predicate21 at h21
  unfold Predicate25 at h25
  unfold Predicate30 at h30
  unfold Predicate100 at h100
  unfold Predicate101 at h101
  linarith only [h0, h1, h2, h3, h5, h6, h8, h9, h11, h12, h14, h15, h16, h21, h25, h30, h100, h101]
private theorem cut22 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate3 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h8 : Predicate8 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h13 : Predicate13 x) (h15 : Predicate15 x) (h16 : Predicate16 x) (h17 : Predicate17 x) (h22 : Predicate22 x) (h24 : Predicate24 x) (h25 : Predicate25 x) (h30 : Predicate30 x) (h100 : Predicate100 x) (h101 : Predicate101 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate1 at h1
  unfold Predicate2 at h2
  unfold Predicate3 at h3
  unfold Predicate5 at h5
  unfold Predicate6 at h6
  unfold Predicate8 at h8
  unfold Predicate11 at h11
  unfold Predicate12 at h12
  unfold Predicate13 at h13
  unfold Predicate15 at h15
  unfold Predicate16 at h16
  unfold Predicate17 at h17
  unfold Predicate22 at h22
  unfold Predicate24 at h24
  unfold Predicate25 at h25
  unfold Predicate30 at h30
  unfold Predicate100 at h100
  unfold Predicate101 at h101
  linarith only [h0, h1, h2, h3, h5, h6, h8, h11, h12, h13, h15, h16, h17, h22, h24, h25, h30, h100, h101]
private theorem cut23 (x : ℕ→ℚ) (h0 : Predicate0 x) (h1 : Predicate1 x) (h2 : Predicate2 x) (h3 : Predicate3 x) (h5 : Predicate5 x) (h6 : Predicate6 x) (h8 : Predicate8 x) (h9 : Predicate9 x) (h11 : Predicate11 x) (h12 : Predicate12 x) (h13 : Predicate13 x) (h15 : Predicate15 x) (h16 : Predicate16 x) (h17 : Predicate17 x) (h23 : Predicate23 x) (h24 : Predicate24 x) (h25 : Predicate25 x) (h30 : Predicate30 x) (h100 : Predicate100 x) (h101 : Predicate101 x) : False := by
  unfold Predicate0 at h0
  unfold Predicate1 at h1
  unfold Predicate2 at h2
  unfold Predicate3 at h3
  unfold Predicate5 at h5
  unfold Predicate6 at h6
  unfold Predicate8 at h8
  unfold Predicate9 at h9
  unfold Predicate11 at h11
  unfold Predicate12 at h12
  unfold Predicate13 at h13
  unfold Predicate15 at h15
  unfold Predicate16 at h16
  unfold Predicate17 at h17
  unfold Predicate23 at h23
  unfold Predicate24 at h24
  unfold Predicate25 at h25
  unfold Predicate30 at h30
  unfold Predicate100 at h100
  unfold Predicate101 at h101
  linarith only [h0, h1, h2, h3, h5, h6, h8, h9, h11, h12, h13, h15, h16, h17, h23, h24, h25, h30, h100, h101]
theorem exclude_rows (x : ℕ → ℚ) (_hx : x 0=1) (source : NativeRows x)
    (rows0 : PriceFailure x) (rows1 : CompanionUpper x) (rows2 : PolarUpper x) (rows3 : FirstPlaneUpper x) : False := by
  rcases rows0 with p|p|p|p|p|p <;> rcases rows1 with h|h <;> rcases rows2 with u|u <;> rcases rows3 with v|v
  · exact cut0 x source.row2 source.row4 source.row6 source.row7 source.row8 source.row9 source.row10 source.row11 source.row14 source.row15 source.row16 source.row18 p h
  · exact cut0 x source.row2 source.row4 source.row6 source.row7 source.row8 source.row9 source.row10 source.row11 source.row14 source.row15 source.row16 source.row18 p h
  · exact cut0 x source.row2 source.row4 source.row6 source.row7 source.row8 source.row9 source.row10 source.row11 source.row14 source.row15 source.row16 source.row18 p h
  · exact cut0 x source.row2 source.row4 source.row6 source.row7 source.row8 source.row9 source.row10 source.row11 source.row14 source.row15 source.row16 source.row18 p h
  · exact cut1 x source.row2 source.row4 source.row6 source.row7 source.row8 source.row9 source.row11 source.row12 source.row14 source.row15 source.row16 source.row18 p u h
  · exact cut1 x source.row2 source.row4 source.row6 source.row7 source.row8 source.row9 source.row11 source.row12 source.row14 source.row15 source.row16 source.row18 p u h
  · exact cut2 x source.row2 source.row4 source.row6 source.row7 source.row8 source.row11 source.row12 source.row13 source.row15 source.row16 source.row17 source.row18 p v u h
  · exact cut3 x source.row2 source.row4 source.row6 source.row7 source.row8 source.row9 source.row11 source.row12 source.row13 source.row15 source.row16 source.row17 source.row18 p v u h
  · exact cut4 x source.row2 source.row4 source.row5 source.row6 source.row7 source.row8 source.row9 source.row10 source.row11 source.row14 source.row15 source.row16 source.row18 h p
  · exact cut4 x source.row2 source.row4 source.row5 source.row6 source.row7 source.row8 source.row9 source.row10 source.row11 source.row14 source.row15 source.row16 source.row18 h p
  · exact cut4 x source.row2 source.row4 source.row5 source.row6 source.row7 source.row8 source.row9 source.row10 source.row11 source.row14 source.row15 source.row16 source.row18 h p
  · exact cut4 x source.row2 source.row4 source.row5 source.row6 source.row7 source.row8 source.row9 source.row10 source.row11 source.row14 source.row15 source.row16 source.row18 h p
  · exact cut5 x source.row2 source.row4 source.row5 source.row6 source.row7 source.row8 source.row9 source.row11 source.row12 source.row14 source.row15 source.row16 source.row18 u h p
  · exact cut5 x source.row2 source.row4 source.row5 source.row6 source.row7 source.row8 source.row9 source.row11 source.row12 source.row14 source.row15 source.row16 source.row18 u h p
  · exact cut6 x source.row2 source.row4 source.row5 source.row6 source.row7 source.row8 source.row11 source.row12 source.row13 source.row15 source.row16 source.row17 source.row18 v u h p
  · exact cut7 x source.row2 source.row4 source.row5 source.row6 source.row7 source.row8 source.row9 source.row11 source.row12 source.row13 source.row15 source.row16 source.row17 source.row18 v u h p
  · exact cut8 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row10 source.row11 source.row14 source.row15 source.row16 h p source.row100 source.row101
  · exact cut8 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row10 source.row11 source.row14 source.row15 source.row16 h p source.row100 source.row101
  · exact cut8 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row10 source.row11 source.row14 source.row15 source.row16 h p source.row100 source.row101
  · exact cut8 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row10 source.row11 source.row14 source.row15 source.row16 h p source.row100 source.row101
  · exact cut9 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row11 source.row12 source.row14 source.row15 source.row16 u h p source.row100 source.row101
  · exact cut9 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row11 source.row12 source.row14 source.row15 source.row16 u h p source.row100 source.row101
  · exact cut10 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row11 source.row12 source.row13 source.row15 source.row16 source.row17 v u h p source.row100 source.row101
  · exact cut11 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row11 source.row12 source.row13 source.row15 source.row16 source.row17 v u h p source.row100 source.row101
  · exact cut12 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row10 source.row11 source.row14 source.row15 source.row16 h p source.row100 source.row101
  · exact cut12 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row10 source.row11 source.row14 source.row15 source.row16 h p source.row100 source.row101
  · exact cut12 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row10 source.row11 source.row14 source.row15 source.row16 h p source.row100 source.row101
  · exact cut12 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row10 source.row11 source.row14 source.row15 source.row16 h p source.row100 source.row101
  · exact cut13 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row11 source.row12 source.row14 source.row15 source.row16 u h p source.row100 source.row101
  · exact cut13 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row11 source.row12 source.row14 source.row15 source.row16 u h p source.row100 source.row101
  · exact cut14 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row11 source.row12 source.row13 source.row15 source.row16 source.row17 v u h p source.row100 source.row101
  · exact cut15 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row11 source.row12 source.row13 source.row15 source.row16 source.row17 v u h p source.row100 source.row101
  · exact cut16 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row10 source.row11 source.row14 source.row15 source.row16 h p source.row100 source.row101
  · exact cut16 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row10 source.row11 source.row14 source.row15 source.row16 h p source.row100 source.row101
  · exact cut16 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row10 source.row11 source.row14 source.row15 source.row16 h p source.row100 source.row101
  · exact cut16 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row10 source.row11 source.row14 source.row15 source.row16 h p source.row100 source.row101
  · exact cut17 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row11 source.row12 source.row14 source.row15 source.row16 u h p source.row100 source.row101
  · exact cut17 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row11 source.row12 source.row14 source.row15 source.row16 u h p source.row100 source.row101
  · exact cut18 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row11 source.row12 source.row13 source.row15 source.row16 source.row17 v u h p source.row100 source.row101
  · exact cut19 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row11 source.row12 source.row13 source.row15 source.row16 source.row17 v u h p source.row100 source.row101
  · exact cut20 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row10 source.row11 source.row14 source.row15 source.row16 h p source.row100 source.row101
  · exact cut20 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row10 source.row11 source.row14 source.row15 source.row16 h p source.row100 source.row101
  · exact cut20 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row10 source.row11 source.row14 source.row15 source.row16 h p source.row100 source.row101
  · exact cut20 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row10 source.row11 source.row14 source.row15 source.row16 h p source.row100 source.row101
  · exact cut21 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row11 source.row12 source.row14 source.row15 source.row16 u h p source.row100 source.row101
  · exact cut21 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row11 source.row12 source.row14 source.row15 source.row16 u h p source.row100 source.row101
  · exact cut22 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row11 source.row12 source.row13 source.row15 source.row16 source.row17 v u h p source.row100 source.row101
  · exact cut23 x source.row0 source.row1 source.row2 source.row3 source.row5 source.row6 source.row8 source.row9 source.row11 source.row12 source.row13 source.row15 source.row16 source.row17 v u h p source.row100 source.row101
private theorem lift_nonneg_price_failure_extended {a : ℤ} (h : (0:ℚ)≤a) : 0≤a := by exact_mod_cast h
theorem price_failure_extended {x : ℕ→ℚ} {wf n₀ n₁ n₃ e : ℤ}
    (w : x 2=wf) (a : x 4=n₀) (b : x 5=n₁) (c : x 6=n₃) (d : x 7=e)
    (no : ¬B6412JointH16Total.EncodedPass wf n₀ n₁ n₃ e) : PriceFailure x := by
  by_contra h
  apply no
  unfold PriceFailure at h
  push_neg at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  unfold Predicate19 at h₁; unfold Predicate26 at h₂; unfold Predicate27 at h₃; unfold Predicate28 at h₄; unfold Predicate29 at h₅; unfold Predicate30 at h₆
  rw [a,b,c,d] at h₁
  rw [w,a,b,c,d] at h₂ h₃ h₄ h₅ h₆
  refine ⟨?_,?_,?_⟩
  · apply lift_nonneg_price_failure_extended; push_cast; linarith only [h₁]
  · apply lift_nonneg_price_failure_extended; push_cast; linarith only [h₂]
  · intro q hq upper
    apply (Int.cast_pos (R := ℚ)).mp
    rcases hq with rfl|rfl <;> cases upper <;> norm_num [B6412JointH16Total.encodedMargin] <;> push_cast <;>
      linarith only [h₃,h₄,h₅,h₆]
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.alphaDiscriminantJoint6412
