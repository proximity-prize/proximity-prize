import ProximityPrize.SubmissionBinaryLower.CrossDirectDefs
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.CrossDirect6412
set_option autoImplicit false
private theorem cert_4_0 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate19 x) (z1 : B6412DirectRaw.Predicate2 x) (z2 : B6412DirectRaw.Predicate4 x) (z3 : B6412DirectRaw.Predicate6 x) (z4 : B6412DirectRaw.Predicate7 x) (z5 : P100 x) : False := by
  unfold B6412DirectRaw.Predicate19 at z0
  unfold B6412DirectRaw.Predicate2 at z1
  unfold B6412DirectRaw.Predicate4 at z2
  unfold B6412DirectRaw.Predicate6 at z3
  unfold B6412DirectRaw.Predicate7 at z4
  unfold P100 at z5
  linarith only [z0, z1, z2, z3, z4, z5]

private theorem cert_4_1 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate2 x) (z1 : B6412DirectRaw.Predicate29 x) (z2 : B6412DirectRaw.Predicate4 x) (z3 : B6412DirectRaw.Predicate5 x) (z4 : B6412DirectRaw.Predicate6 x) (z5 : B6412DirectRaw.Predicate7 x) (z6 : P100 x) : False := by
  unfold B6412DirectRaw.Predicate2 at z0
  unfold B6412DirectRaw.Predicate29 at z1
  unfold B6412DirectRaw.Predicate4 at z2
  unfold B6412DirectRaw.Predicate5 at z3
  unfold B6412DirectRaw.Predicate6 at z4
  unfold B6412DirectRaw.Predicate7 at z5
  unfold P100 at z6
  linarith only [z0, z1, z2, z3, z4, z5, z6]

private theorem cert_4_2 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate1 x) (z2 : B6412DirectRaw.Predicate10 x) (z3 : B6412DirectRaw.Predicate11 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate20 x) (z11 : B6412DirectRaw.Predicate21 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : P702 x) (z16 : P714 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate1 at z1
  unfold B6412DirectRaw.Predicate10 at z2
  unfold B6412DirectRaw.Predicate11 at z3
  unfold B6412DirectRaw.Predicate13 at z4
  unfold B6412DirectRaw.Predicate14 at z5
  unfold B6412DirectRaw.Predicate15 at z6
  unfold B6412DirectRaw.Predicate17 at z7
  unfold B6412DirectRaw.Predicate18 at z8
  unfold B6412DirectRaw.Predicate2 at z9
  unfold B6412DirectRaw.Predicate20 at z10
  unfold B6412DirectRaw.Predicate21 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold P702 at z15
  unfold P714 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_4_3 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate10 at z1
  unfold B6412DirectRaw.Predicate11 at z2
  unfold B6412DirectRaw.Predicate13 at z3
  unfold B6412DirectRaw.Predicate14 at z4
  unfold B6412DirectRaw.Predicate15 at z5
  unfold B6412DirectRaw.Predicate17 at z6
  unfold B6412DirectRaw.Predicate18 at z7
  unfold B6412DirectRaw.Predicate2 at z8
  unfold B6412DirectRaw.Predicate20 at z9
  unfold B6412DirectRaw.Predicate26 at z10
  unfold B6412DirectRaw.Predicate30 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_4_4 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate10 at z1
  unfold B6412DirectRaw.Predicate11 at z2
  unfold B6412DirectRaw.Predicate13 at z3
  unfold B6412DirectRaw.Predicate14 at z4
  unfold B6412DirectRaw.Predicate15 at z5
  unfold B6412DirectRaw.Predicate17 at z6
  unfold B6412DirectRaw.Predicate18 at z7
  unfold B6412DirectRaw.Predicate2 at z8
  unfold B6412DirectRaw.Predicate20 at z9
  unfold B6412DirectRaw.Predicate27 at z10
  unfold B6412DirectRaw.Predicate30 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold B6412DirectRaw.Predicate9 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_4_5 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate30 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate10 at z1
  unfold B6412DirectRaw.Predicate11 at z2
  unfold B6412DirectRaw.Predicate12 at z3
  unfold B6412DirectRaw.Predicate13 at z4
  unfold B6412DirectRaw.Predicate14 at z5
  unfold B6412DirectRaw.Predicate15 at z6
  unfold B6412DirectRaw.Predicate17 at z7
  unfold B6412DirectRaw.Predicate18 at z8
  unfold B6412DirectRaw.Predicate2 at z9
  unfold B6412DirectRaw.Predicate21 at z10
  unfold B6412DirectRaw.Predicate28 at z11
  unfold B6412DirectRaw.Predicate30 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_4_6 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate30 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate11 at z1
  unfold B6412DirectRaw.Predicate12 at z2
  unfold B6412DirectRaw.Predicate13 at z3
  unfold B6412DirectRaw.Predicate14 at z4
  unfold B6412DirectRaw.Predicate15 at z5
  unfold B6412DirectRaw.Predicate17 at z6
  unfold B6412DirectRaw.Predicate18 at z7
  unfold B6412DirectRaw.Predicate2 at z8
  unfold B6412DirectRaw.Predicate22 at z9
  unfold B6412DirectRaw.Predicate26 at z10
  unfold B6412DirectRaw.Predicate28 at z11
  unfold B6412DirectRaw.Predicate30 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_4_7 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate11 at z1
  unfold B6412DirectRaw.Predicate12 at z2
  unfold B6412DirectRaw.Predicate13 at z3
  unfold B6412DirectRaw.Predicate16 at z4
  unfold B6412DirectRaw.Predicate17 at z5
  unfold B6412DirectRaw.Predicate18 at z6
  unfold B6412DirectRaw.Predicate2 at z7
  unfold B6412DirectRaw.Predicate23 at z8
  unfold B6412DirectRaw.Predicate25 at z9
  unfold B6412DirectRaw.Predicate28 at z10
  unfold B6412DirectRaw.Predicate30 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_4_8 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate11 at z1
  unfold B6412DirectRaw.Predicate12 at z2
  unfold B6412DirectRaw.Predicate13 at z3
  unfold B6412DirectRaw.Predicate16 at z4
  unfold B6412DirectRaw.Predicate17 at z5
  unfold B6412DirectRaw.Predicate18 at z6
  unfold B6412DirectRaw.Predicate2 at z7
  unfold B6412DirectRaw.Predicate24 at z8
  unfold B6412DirectRaw.Predicate25 at z9
  unfold B6412DirectRaw.Predicate28 at z10
  unfold B6412DirectRaw.Predicate30 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_4_9 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate30 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate10 at z1
  unfold B6412DirectRaw.Predicate11 at z2
  unfold B6412DirectRaw.Predicate12 at z3
  unfold B6412DirectRaw.Predicate13 at z4
  unfold B6412DirectRaw.Predicate14 at z5
  unfold B6412DirectRaw.Predicate15 at z6
  unfold B6412DirectRaw.Predicate17 at z7
  unfold B6412DirectRaw.Predicate18 at z8
  unfold B6412DirectRaw.Predicate2 at z9
  unfold B6412DirectRaw.Predicate27 at z10
  unfold B6412DirectRaw.Predicate28 at z11
  unfold B6412DirectRaw.Predicate30 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold B6412DirectRaw.Predicate9 at z17
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_4_10 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate1 x) (z2 : B6412DirectRaw.Predicate10 x) (z3 : B6412DirectRaw.Predicate11 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate20 x) (z11 : B6412DirectRaw.Predicate26 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : P702 x) (z16 : P714 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate1 at z1
  unfold B6412DirectRaw.Predicate10 at z2
  unfold B6412DirectRaw.Predicate11 at z3
  unfold B6412DirectRaw.Predicate13 at z4
  unfold B6412DirectRaw.Predicate14 at z5
  unfold B6412DirectRaw.Predicate15 at z6
  unfold B6412DirectRaw.Predicate17 at z7
  unfold B6412DirectRaw.Predicate18 at z8
  unfold B6412DirectRaw.Predicate2 at z9
  unfold B6412DirectRaw.Predicate20 at z10
  unfold B6412DirectRaw.Predicate26 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold P702 at z15
  unfold P714 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_4_11 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate1 x) (z2 : B6412DirectRaw.Predicate10 x) (z3 : B6412DirectRaw.Predicate11 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate20 x) (z11 : B6412DirectRaw.Predicate27 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : B6412DirectRaw.Predicate9 x) (z16 : P702 x) (z17 : P714 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate1 at z1
  unfold B6412DirectRaw.Predicate10 at z2
  unfold B6412DirectRaw.Predicate11 at z3
  unfold B6412DirectRaw.Predicate13 at z4
  unfold B6412DirectRaw.Predicate14 at z5
  unfold B6412DirectRaw.Predicate15 at z6
  unfold B6412DirectRaw.Predicate17 at z7
  unfold B6412DirectRaw.Predicate18 at z8
  unfold B6412DirectRaw.Predicate2 at z9
  unfold B6412DirectRaw.Predicate20 at z10
  unfold B6412DirectRaw.Predicate27 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold B6412DirectRaw.Predicate9 at z15
  unfold P702 at z16
  unfold P714 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_4_12 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate1 x) (z2 : B6412DirectRaw.Predicate10 x) (z3 : B6412DirectRaw.Predicate11 x) (z4 : B6412DirectRaw.Predicate12 x) (z5 : B6412DirectRaw.Predicate13 x) (z6 : B6412DirectRaw.Predicate14 x) (z7 : B6412DirectRaw.Predicate15 x) (z8 : B6412DirectRaw.Predicate17 x) (z9 : B6412DirectRaw.Predicate18 x) (z10 : B6412DirectRaw.Predicate2 x) (z11 : B6412DirectRaw.Predicate21 x) (z12 : B6412DirectRaw.Predicate28 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P714 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate1 at z1
  unfold B6412DirectRaw.Predicate10 at z2
  unfold B6412DirectRaw.Predicate11 at z3
  unfold B6412DirectRaw.Predicate12 at z4
  unfold B6412DirectRaw.Predicate13 at z5
  unfold B6412DirectRaw.Predicate14 at z6
  unfold B6412DirectRaw.Predicate15 at z7
  unfold B6412DirectRaw.Predicate17 at z8
  unfold B6412DirectRaw.Predicate18 at z9
  unfold B6412DirectRaw.Predicate2 at z10
  unfold B6412DirectRaw.Predicate21 at z11
  unfold B6412DirectRaw.Predicate28 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold P702 at z16
  unfold P714 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_4_13 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate1 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate22 x) (z11 : B6412DirectRaw.Predicate26 x) (z12 : B6412DirectRaw.Predicate28 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P714 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate1 at z1
  unfold B6412DirectRaw.Predicate11 at z2
  unfold B6412DirectRaw.Predicate12 at z3
  unfold B6412DirectRaw.Predicate13 at z4
  unfold B6412DirectRaw.Predicate14 at z5
  unfold B6412DirectRaw.Predicate15 at z6
  unfold B6412DirectRaw.Predicate17 at z7
  unfold B6412DirectRaw.Predicate18 at z8
  unfold B6412DirectRaw.Predicate2 at z9
  unfold B6412DirectRaw.Predicate22 at z10
  unfold B6412DirectRaw.Predicate26 at z11
  unfold B6412DirectRaw.Predicate28 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold P702 at z16
  unfold P714 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_4_14 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate11 at z1
  unfold B6412DirectRaw.Predicate12 at z2
  unfold B6412DirectRaw.Predicate13 at z3
  unfold B6412DirectRaw.Predicate16 at z4
  unfold B6412DirectRaw.Predicate17 at z5
  unfold B6412DirectRaw.Predicate18 at z6
  unfold B6412DirectRaw.Predicate2 at z7
  unfold B6412DirectRaw.Predicate23 at z8
  unfold B6412DirectRaw.Predicate25 at z9
  unfold B6412DirectRaw.Predicate28 at z10
  unfold B6412DirectRaw.Predicate30 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_4_15 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate11 at z1
  unfold B6412DirectRaw.Predicate12 at z2
  unfold B6412DirectRaw.Predicate13 at z3
  unfold B6412DirectRaw.Predicate16 at z4
  unfold B6412DirectRaw.Predicate17 at z5
  unfold B6412DirectRaw.Predicate18 at z6
  unfold B6412DirectRaw.Predicate2 at z7
  unfold B6412DirectRaw.Predicate24 at z8
  unfold B6412DirectRaw.Predicate25 at z9
  unfold B6412DirectRaw.Predicate28 at z10
  unfold B6412DirectRaw.Predicate30 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_4_16 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate30 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate10 at z1
  unfold B6412DirectRaw.Predicate11 at z2
  unfold B6412DirectRaw.Predicate12 at z3
  unfold B6412DirectRaw.Predicate13 at z4
  unfold B6412DirectRaw.Predicate14 at z5
  unfold B6412DirectRaw.Predicate15 at z6
  unfold B6412DirectRaw.Predicate17 at z7
  unfold B6412DirectRaw.Predicate18 at z8
  unfold B6412DirectRaw.Predicate2 at z9
  unfold B6412DirectRaw.Predicate27 at z10
  unfold B6412DirectRaw.Predicate28 at z11
  unfold B6412DirectRaw.Predicate30 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold B6412DirectRaw.Predicate9 at z17
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_4_17 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate1 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate16 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate23 x) (z10 : B6412DirectRaw.Predicate25 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : P702 x) (z16 : P714 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate1 at z1
  unfold B6412DirectRaw.Predicate11 at z2
  unfold B6412DirectRaw.Predicate12 at z3
  unfold B6412DirectRaw.Predicate13 at z4
  unfold B6412DirectRaw.Predicate16 at z5
  unfold B6412DirectRaw.Predicate17 at z6
  unfold B6412DirectRaw.Predicate18 at z7
  unfold B6412DirectRaw.Predicate2 at z8
  unfold B6412DirectRaw.Predicate23 at z9
  unfold B6412DirectRaw.Predicate25 at z10
  unfold B6412DirectRaw.Predicate28 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold P702 at z15
  unfold P714 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_4_18 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate1 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate16 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate24 x) (z10 : B6412DirectRaw.Predicate25 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : P702 x) (z16 : P714 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate1 at z1
  unfold B6412DirectRaw.Predicate11 at z2
  unfold B6412DirectRaw.Predicate12 at z3
  unfold B6412DirectRaw.Predicate13 at z4
  unfold B6412DirectRaw.Predicate16 at z5
  unfold B6412DirectRaw.Predicate17 at z6
  unfold B6412DirectRaw.Predicate18 at z7
  unfold B6412DirectRaw.Predicate2 at z8
  unfold B6412DirectRaw.Predicate24 at z9
  unfold B6412DirectRaw.Predicate25 at z10
  unfold B6412DirectRaw.Predicate28 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold P702 at z15
  unfold P714 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_4_19 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate1 x) (z2 : B6412DirectRaw.Predicate10 x) (z3 : B6412DirectRaw.Predicate11 x) (z4 : B6412DirectRaw.Predicate12 x) (z5 : B6412DirectRaw.Predicate13 x) (z6 : B6412DirectRaw.Predicate14 x) (z7 : B6412DirectRaw.Predicate15 x) (z8 : B6412DirectRaw.Predicate17 x) (z9 : B6412DirectRaw.Predicate18 x) (z10 : B6412DirectRaw.Predicate2 x) (z11 : B6412DirectRaw.Predicate27 x) (z12 : B6412DirectRaw.Predicate28 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : P702 x) (z18 : P714 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate1 at z1
  unfold B6412DirectRaw.Predicate10 at z2
  unfold B6412DirectRaw.Predicate11 at z3
  unfold B6412DirectRaw.Predicate12 at z4
  unfold B6412DirectRaw.Predicate13 at z5
  unfold B6412DirectRaw.Predicate14 at z6
  unfold B6412DirectRaw.Predicate15 at z7
  unfold B6412DirectRaw.Predicate17 at z8
  unfold B6412DirectRaw.Predicate18 at z9
  unfold B6412DirectRaw.Predicate2 at z10
  unfold B6412DirectRaw.Predicate27 at z11
  unfold B6412DirectRaw.Predicate28 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold B6412DirectRaw.Predicate9 at z16
  unfold P702 at z17
  unfold P714 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

theorem close_4 (x : ℕ→ℚ) (src : B6412DirectRaw.NativeRows x)
    (p0 : BetaKernel.Table.alphaNonzeroCross6412.PriceFailure x)
    (p1 : B6412DirectRaw.CompanionUpper x) (p2 : B6412DirectRaw.FourthUpper x)
    (p3 : B6412DirectRaw.PolarUpper x) (p4 : B6412DirectRaw.SecondPlaneUpper x)
    (p5 : B6412DirectRaw.PriceFailure x) (a100 : P100 x) (a702 : P702 x) : ¬P714 x := by
  intro hsh
  rcases p5 with v5|v5|v5|v5|v5|v5
  · exact cert_4_0 x v5 src.row2 src.row4 src.row6 src.row7 a100
  · exact cert_4_1 x src.row2 v5 src.row4 src.row5 src.row6 src.row7 a100
  · rcases p0 with v0|v0|v0|v0|v0|v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_4_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_3 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_4_4 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
      · rcases p2 with v2|v2|v2
        · exact cert_4_5 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · rcases p3 with v3|v3
          · exact cert_4_6 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
          · rcases p4 with v4|v4
            · exact cert_4_7 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
            · exact cert_4_8 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_4_9 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_4_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_4_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_4_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_4_14 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
            · exact cert_4_15 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_4_16 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_4_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_4_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_4_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_4_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_4_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_4_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_4_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_4_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_4_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_4_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_4_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_4_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_4_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_4_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_4_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_4_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_4_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_4_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_4_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_4_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
  · rcases p0 with v0|v0|v0|v0|v0|v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_4_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_4_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_4_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_4_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_4_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_4_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_4_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_4_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_4_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_4_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_4_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_4_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_4_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_4_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_4_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_4_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_4_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_4_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_4_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_4_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_4_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_4_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_4_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_4_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_4_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_4_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_4_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_4_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_4_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_4_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
  · rcases p0 with v0|v0|v0|v0|v0|v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_4_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_4_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_4_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_4_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_4_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_4_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_4_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_4_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_4_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_4_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_4_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_4_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_4_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_4_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_4_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_4_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_4_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_4_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_4_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_4_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_4_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_4_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_4_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_4_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_4_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_4_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_4_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_4_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_4_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_4_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
  · rcases p0 with v0|v0|v0|v0|v0|v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_4_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_4_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_4_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_4_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_4_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_4_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_4_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_4_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_4_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_4_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_4_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_4_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_4_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_4_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_4_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_4_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_4_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_4_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_4_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_4_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_4_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_4_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_4_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_4_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_4_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_4_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_4_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_4_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_4_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_4_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_4_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh

private theorem cert_5_0 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate19 x) (z1 : B6412DirectRaw.Predicate2 x) (z2 : B6412DirectRaw.Predicate4 x) (z3 : B6412DirectRaw.Predicate6 x) (z4 : B6412DirectRaw.Predicate7 x) (z5 : P100 x) : False := by
  unfold B6412DirectRaw.Predicate19 at z0
  unfold B6412DirectRaw.Predicate2 at z1
  unfold B6412DirectRaw.Predicate4 at z2
  unfold B6412DirectRaw.Predicate6 at z3
  unfold B6412DirectRaw.Predicate7 at z4
  unfold P100 at z5
  linarith only [z0, z1, z2, z3, z4, z5]

private theorem cert_5_1 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate2 x) (z1 : B6412DirectRaw.Predicate29 x) (z2 : B6412DirectRaw.Predicate4 x) (z3 : B6412DirectRaw.Predicate5 x) (z4 : B6412DirectRaw.Predicate6 x) (z5 : B6412DirectRaw.Predicate7 x) (z6 : P100 x) : False := by
  unfold B6412DirectRaw.Predicate2 at z0
  unfold B6412DirectRaw.Predicate29 at z1
  unfold B6412DirectRaw.Predicate4 at z2
  unfold B6412DirectRaw.Predicate5 at z3
  unfold B6412DirectRaw.Predicate6 at z4
  unfold B6412DirectRaw.Predicate7 at z5
  unfold P100 at z6
  linarith only [z0, z1, z2, z3, z4, z5, z6]

private theorem cert_5_2 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate1 x) (z2 : B6412DirectRaw.Predicate10 x) (z3 : B6412DirectRaw.Predicate11 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate20 x) (z11 : B6412DirectRaw.Predicate21 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : P702 x) (z16 : P715 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate1 at z1
  unfold B6412DirectRaw.Predicate10 at z2
  unfold B6412DirectRaw.Predicate11 at z3
  unfold B6412DirectRaw.Predicate13 at z4
  unfold B6412DirectRaw.Predicate14 at z5
  unfold B6412DirectRaw.Predicate15 at z6
  unfold B6412DirectRaw.Predicate17 at z7
  unfold B6412DirectRaw.Predicate18 at z8
  unfold B6412DirectRaw.Predicate2 at z9
  unfold B6412DirectRaw.Predicate20 at z10
  unfold B6412DirectRaw.Predicate21 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold P702 at z15
  unfold P715 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_5_3 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate10 at z1
  unfold B6412DirectRaw.Predicate11 at z2
  unfold B6412DirectRaw.Predicate13 at z3
  unfold B6412DirectRaw.Predicate14 at z4
  unfold B6412DirectRaw.Predicate15 at z5
  unfold B6412DirectRaw.Predicate17 at z6
  unfold B6412DirectRaw.Predicate18 at z7
  unfold B6412DirectRaw.Predicate2 at z8
  unfold B6412DirectRaw.Predicate20 at z9
  unfold B6412DirectRaw.Predicate26 at z10
  unfold B6412DirectRaw.Predicate30 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_5_4 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate10 at z1
  unfold B6412DirectRaw.Predicate11 at z2
  unfold B6412DirectRaw.Predicate13 at z3
  unfold B6412DirectRaw.Predicate14 at z4
  unfold B6412DirectRaw.Predicate15 at z5
  unfold B6412DirectRaw.Predicate17 at z6
  unfold B6412DirectRaw.Predicate18 at z7
  unfold B6412DirectRaw.Predicate2 at z8
  unfold B6412DirectRaw.Predicate20 at z9
  unfold B6412DirectRaw.Predicate27 at z10
  unfold B6412DirectRaw.Predicate30 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold B6412DirectRaw.Predicate9 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_5_5 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate30 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate10 at z1
  unfold B6412DirectRaw.Predicate11 at z2
  unfold B6412DirectRaw.Predicate12 at z3
  unfold B6412DirectRaw.Predicate13 at z4
  unfold B6412DirectRaw.Predicate14 at z5
  unfold B6412DirectRaw.Predicate15 at z6
  unfold B6412DirectRaw.Predicate17 at z7
  unfold B6412DirectRaw.Predicate18 at z8
  unfold B6412DirectRaw.Predicate2 at z9
  unfold B6412DirectRaw.Predicate21 at z10
  unfold B6412DirectRaw.Predicate28 at z11
  unfold B6412DirectRaw.Predicate30 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_5_6 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate30 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate11 at z1
  unfold B6412DirectRaw.Predicate12 at z2
  unfold B6412DirectRaw.Predicate13 at z3
  unfold B6412DirectRaw.Predicate14 at z4
  unfold B6412DirectRaw.Predicate15 at z5
  unfold B6412DirectRaw.Predicate17 at z6
  unfold B6412DirectRaw.Predicate18 at z7
  unfold B6412DirectRaw.Predicate2 at z8
  unfold B6412DirectRaw.Predicate22 at z9
  unfold B6412DirectRaw.Predicate26 at z10
  unfold B6412DirectRaw.Predicate28 at z11
  unfold B6412DirectRaw.Predicate30 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_5_7 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate11 at z1
  unfold B6412DirectRaw.Predicate12 at z2
  unfold B6412DirectRaw.Predicate13 at z3
  unfold B6412DirectRaw.Predicate16 at z4
  unfold B6412DirectRaw.Predicate17 at z5
  unfold B6412DirectRaw.Predicate18 at z6
  unfold B6412DirectRaw.Predicate2 at z7
  unfold B6412DirectRaw.Predicate23 at z8
  unfold B6412DirectRaw.Predicate25 at z9
  unfold B6412DirectRaw.Predicate28 at z10
  unfold B6412DirectRaw.Predicate30 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_5_8 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate11 at z1
  unfold B6412DirectRaw.Predicate12 at z2
  unfold B6412DirectRaw.Predicate13 at z3
  unfold B6412DirectRaw.Predicate16 at z4
  unfold B6412DirectRaw.Predicate17 at z5
  unfold B6412DirectRaw.Predicate18 at z6
  unfold B6412DirectRaw.Predicate2 at z7
  unfold B6412DirectRaw.Predicate24 at z8
  unfold B6412DirectRaw.Predicate25 at z9
  unfold B6412DirectRaw.Predicate28 at z10
  unfold B6412DirectRaw.Predicate30 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_5_9 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate30 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate10 at z1
  unfold B6412DirectRaw.Predicate11 at z2
  unfold B6412DirectRaw.Predicate12 at z3
  unfold B6412DirectRaw.Predicate13 at z4
  unfold B6412DirectRaw.Predicate14 at z5
  unfold B6412DirectRaw.Predicate15 at z6
  unfold B6412DirectRaw.Predicate17 at z7
  unfold B6412DirectRaw.Predicate18 at z8
  unfold B6412DirectRaw.Predicate2 at z9
  unfold B6412DirectRaw.Predicate27 at z10
  unfold B6412DirectRaw.Predicate28 at z11
  unfold B6412DirectRaw.Predicate30 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold B6412DirectRaw.Predicate9 at z17
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_5_10 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate1 x) (z2 : B6412DirectRaw.Predicate10 x) (z3 : B6412DirectRaw.Predicate11 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate20 x) (z11 : B6412DirectRaw.Predicate26 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : P702 x) (z16 : P715 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate1 at z1
  unfold B6412DirectRaw.Predicate10 at z2
  unfold B6412DirectRaw.Predicate11 at z3
  unfold B6412DirectRaw.Predicate13 at z4
  unfold B6412DirectRaw.Predicate14 at z5
  unfold B6412DirectRaw.Predicate15 at z6
  unfold B6412DirectRaw.Predicate17 at z7
  unfold B6412DirectRaw.Predicate18 at z8
  unfold B6412DirectRaw.Predicate2 at z9
  unfold B6412DirectRaw.Predicate20 at z10
  unfold B6412DirectRaw.Predicate26 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold P702 at z15
  unfold P715 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_5_11 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate1 x) (z2 : B6412DirectRaw.Predicate10 x) (z3 : B6412DirectRaw.Predicate11 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate20 x) (z11 : B6412DirectRaw.Predicate27 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : B6412DirectRaw.Predicate9 x) (z16 : P702 x) (z17 : P715 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate1 at z1
  unfold B6412DirectRaw.Predicate10 at z2
  unfold B6412DirectRaw.Predicate11 at z3
  unfold B6412DirectRaw.Predicate13 at z4
  unfold B6412DirectRaw.Predicate14 at z5
  unfold B6412DirectRaw.Predicate15 at z6
  unfold B6412DirectRaw.Predicate17 at z7
  unfold B6412DirectRaw.Predicate18 at z8
  unfold B6412DirectRaw.Predicate2 at z9
  unfold B6412DirectRaw.Predicate20 at z10
  unfold B6412DirectRaw.Predicate27 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold B6412DirectRaw.Predicate9 at z15
  unfold P702 at z16
  unfold P715 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_5_12 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate1 x) (z2 : B6412DirectRaw.Predicate10 x) (z3 : B6412DirectRaw.Predicate11 x) (z4 : B6412DirectRaw.Predicate12 x) (z5 : B6412DirectRaw.Predicate13 x) (z6 : B6412DirectRaw.Predicate14 x) (z7 : B6412DirectRaw.Predicate15 x) (z8 : B6412DirectRaw.Predicate17 x) (z9 : B6412DirectRaw.Predicate18 x) (z10 : B6412DirectRaw.Predicate2 x) (z11 : B6412DirectRaw.Predicate21 x) (z12 : B6412DirectRaw.Predicate28 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P715 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate1 at z1
  unfold B6412DirectRaw.Predicate10 at z2
  unfold B6412DirectRaw.Predicate11 at z3
  unfold B6412DirectRaw.Predicate12 at z4
  unfold B6412DirectRaw.Predicate13 at z5
  unfold B6412DirectRaw.Predicate14 at z6
  unfold B6412DirectRaw.Predicate15 at z7
  unfold B6412DirectRaw.Predicate17 at z8
  unfold B6412DirectRaw.Predicate18 at z9
  unfold B6412DirectRaw.Predicate2 at z10
  unfold B6412DirectRaw.Predicate21 at z11
  unfold B6412DirectRaw.Predicate28 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold P702 at z16
  unfold P715 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_5_13 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate1 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate22 x) (z11 : B6412DirectRaw.Predicate26 x) (z12 : B6412DirectRaw.Predicate28 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P715 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate1 at z1
  unfold B6412DirectRaw.Predicate11 at z2
  unfold B6412DirectRaw.Predicate12 at z3
  unfold B6412DirectRaw.Predicate13 at z4
  unfold B6412DirectRaw.Predicate14 at z5
  unfold B6412DirectRaw.Predicate15 at z6
  unfold B6412DirectRaw.Predicate17 at z7
  unfold B6412DirectRaw.Predicate18 at z8
  unfold B6412DirectRaw.Predicate2 at z9
  unfold B6412DirectRaw.Predicate22 at z10
  unfold B6412DirectRaw.Predicate26 at z11
  unfold B6412DirectRaw.Predicate28 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold P702 at z16
  unfold P715 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_5_14 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate11 at z1
  unfold B6412DirectRaw.Predicate12 at z2
  unfold B6412DirectRaw.Predicate13 at z3
  unfold B6412DirectRaw.Predicate16 at z4
  unfold B6412DirectRaw.Predicate17 at z5
  unfold B6412DirectRaw.Predicate18 at z6
  unfold B6412DirectRaw.Predicate2 at z7
  unfold B6412DirectRaw.Predicate23 at z8
  unfold B6412DirectRaw.Predicate25 at z9
  unfold B6412DirectRaw.Predicate28 at z10
  unfold B6412DirectRaw.Predicate30 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_5_15 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate11 at z1
  unfold B6412DirectRaw.Predicate12 at z2
  unfold B6412DirectRaw.Predicate13 at z3
  unfold B6412DirectRaw.Predicate16 at z4
  unfold B6412DirectRaw.Predicate17 at z5
  unfold B6412DirectRaw.Predicate18 at z6
  unfold B6412DirectRaw.Predicate2 at z7
  unfold B6412DirectRaw.Predicate24 at z8
  unfold B6412DirectRaw.Predicate25 at z9
  unfold B6412DirectRaw.Predicate28 at z10
  unfold B6412DirectRaw.Predicate30 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_5_16 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate30 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate10 at z1
  unfold B6412DirectRaw.Predicate11 at z2
  unfold B6412DirectRaw.Predicate12 at z3
  unfold B6412DirectRaw.Predicate13 at z4
  unfold B6412DirectRaw.Predicate14 at z5
  unfold B6412DirectRaw.Predicate15 at z6
  unfold B6412DirectRaw.Predicate17 at z7
  unfold B6412DirectRaw.Predicate18 at z8
  unfold B6412DirectRaw.Predicate2 at z9
  unfold B6412DirectRaw.Predicate27 at z10
  unfold B6412DirectRaw.Predicate28 at z11
  unfold B6412DirectRaw.Predicate30 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold B6412DirectRaw.Predicate9 at z17
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_5_17 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate1 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate16 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate23 x) (z10 : B6412DirectRaw.Predicate25 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : P702 x) (z16 : P715 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate1 at z1
  unfold B6412DirectRaw.Predicate11 at z2
  unfold B6412DirectRaw.Predicate12 at z3
  unfold B6412DirectRaw.Predicate13 at z4
  unfold B6412DirectRaw.Predicate16 at z5
  unfold B6412DirectRaw.Predicate17 at z6
  unfold B6412DirectRaw.Predicate18 at z7
  unfold B6412DirectRaw.Predicate2 at z8
  unfold B6412DirectRaw.Predicate23 at z9
  unfold B6412DirectRaw.Predicate25 at z10
  unfold B6412DirectRaw.Predicate28 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold P702 at z15
  unfold P715 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_5_18 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate1 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate16 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate24 x) (z10 : B6412DirectRaw.Predicate25 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : P702 x) (z16 : P715 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate1 at z1
  unfold B6412DirectRaw.Predicate11 at z2
  unfold B6412DirectRaw.Predicate12 at z3
  unfold B6412DirectRaw.Predicate13 at z4
  unfold B6412DirectRaw.Predicate16 at z5
  unfold B6412DirectRaw.Predicate17 at z6
  unfold B6412DirectRaw.Predicate18 at z7
  unfold B6412DirectRaw.Predicate2 at z8
  unfold B6412DirectRaw.Predicate24 at z9
  unfold B6412DirectRaw.Predicate25 at z10
  unfold B6412DirectRaw.Predicate28 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold P702 at z15
  unfold P715 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_5_19 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate1 x) (z2 : B6412DirectRaw.Predicate10 x) (z3 : B6412DirectRaw.Predicate11 x) (z4 : B6412DirectRaw.Predicate12 x) (z5 : B6412DirectRaw.Predicate13 x) (z6 : B6412DirectRaw.Predicate14 x) (z7 : B6412DirectRaw.Predicate15 x) (z8 : B6412DirectRaw.Predicate17 x) (z9 : B6412DirectRaw.Predicate18 x) (z10 : B6412DirectRaw.Predicate2 x) (z11 : B6412DirectRaw.Predicate27 x) (z12 : B6412DirectRaw.Predicate28 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : P702 x) (z18 : P715 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate1 at z1
  unfold B6412DirectRaw.Predicate10 at z2
  unfold B6412DirectRaw.Predicate11 at z3
  unfold B6412DirectRaw.Predicate12 at z4
  unfold B6412DirectRaw.Predicate13 at z5
  unfold B6412DirectRaw.Predicate14 at z6
  unfold B6412DirectRaw.Predicate15 at z7
  unfold B6412DirectRaw.Predicate17 at z8
  unfold B6412DirectRaw.Predicate18 at z9
  unfold B6412DirectRaw.Predicate2 at z10
  unfold B6412DirectRaw.Predicate27 at z11
  unfold B6412DirectRaw.Predicate28 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold B6412DirectRaw.Predicate9 at z16
  unfold P702 at z17
  unfold P715 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

theorem close_5 (x : ℕ→ℚ) (src : B6412DirectRaw.NativeRows x)
    (p0 : BetaKernel.Table.alphaNonzeroCross6412.PriceFailure x)
    (p1 : B6412DirectRaw.CompanionUpper x) (p2 : B6412DirectRaw.FourthUpper x)
    (p3 : B6412DirectRaw.PolarUpper x) (p4 : B6412DirectRaw.SecondPlaneUpper x)
    (p5 : B6412DirectRaw.PriceFailure x) (a100 : P100 x) (a702 : P702 x) : ¬P715 x := by
  intro hsh
  rcases p5 with v5|v5|v5|v5|v5|v5
  · exact cert_5_0 x v5 src.row2 src.row4 src.row6 src.row7 a100
  · exact cert_5_1 x src.row2 v5 src.row4 src.row5 src.row6 src.row7 a100
  · rcases p0 with v0|v0|v0|v0|v0|v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_5_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_3 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_5_4 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
      · rcases p2 with v2|v2|v2
        · exact cert_5_5 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · rcases p3 with v3|v3
          · exact cert_5_6 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
          · rcases p4 with v4|v4
            · exact cert_5_7 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
            · exact cert_5_8 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_5_9 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_5_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_5_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_5_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_5_14 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
            · exact cert_5_15 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_5_16 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_5_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_5_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_5_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_5_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_5_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_5_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_5_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_5_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_5_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_5_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_5_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_5_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_5_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_5_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_5_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_5_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_5_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_5_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_5_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_5_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
  · rcases p0 with v0|v0|v0|v0|v0|v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_5_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_5_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_5_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_5_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_5_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_5_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_5_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_5_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_5_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_5_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_5_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_5_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_5_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_5_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_5_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_5_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_5_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_5_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_5_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_5_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_5_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_5_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_5_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_5_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_5_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_5_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_5_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_5_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_5_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_5_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
  · rcases p0 with v0|v0|v0|v0|v0|v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_5_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_5_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_5_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_5_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_5_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_5_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_5_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_5_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_5_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_5_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_5_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_5_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_5_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_5_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_5_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_5_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_5_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_5_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_5_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_5_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_5_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_5_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_5_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_5_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_5_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_5_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_5_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_5_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_5_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_5_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
  · rcases p0 with v0|v0|v0|v0|v0|v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_5_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_5_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_5_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_5_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_5_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_5_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_5_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_5_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_5_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_5_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_5_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_5_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_5_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_5_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_5_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_5_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_5_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_5_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_5_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_5_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_5_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_5_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_5_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_5_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_5_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_5_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_5_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_5_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_5_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_5_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_5_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh

private theorem cert_6_0 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate19 x) (z1 : B6412DirectRaw.Predicate2 x) (z2 : B6412DirectRaw.Predicate4 x) (z3 : B6412DirectRaw.Predicate6 x) (z4 : B6412DirectRaw.Predicate7 x) (z5 : P100 x) : False := by
  unfold B6412DirectRaw.Predicate19 at z0
  unfold B6412DirectRaw.Predicate2 at z1
  unfold B6412DirectRaw.Predicate4 at z2
  unfold B6412DirectRaw.Predicate6 at z3
  unfold B6412DirectRaw.Predicate7 at z4
  unfold P100 at z5
  linarith only [z0, z1, z2, z3, z4, z5]

private theorem cert_6_1 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate2 x) (z1 : B6412DirectRaw.Predicate29 x) (z2 : B6412DirectRaw.Predicate4 x) (z3 : B6412DirectRaw.Predicate5 x) (z4 : B6412DirectRaw.Predicate6 x) (z5 : B6412DirectRaw.Predicate7 x) (z6 : P100 x) : False := by
  unfold B6412DirectRaw.Predicate2 at z0
  unfold B6412DirectRaw.Predicate29 at z1
  unfold B6412DirectRaw.Predicate4 at z2
  unfold B6412DirectRaw.Predicate5 at z3
  unfold B6412DirectRaw.Predicate6 at z4
  unfold B6412DirectRaw.Predicate7 at z5
  unfold P100 at z6
  linarith only [z0, z1, z2, z3, z4, z5, z6]

private theorem cert_6_2 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate1 x) (z2 : B6412DirectRaw.Predicate10 x) (z3 : B6412DirectRaw.Predicate11 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate20 x) (z11 : B6412DirectRaw.Predicate21 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : P702 x) (z16 : P716 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate1 at z1
  unfold B6412DirectRaw.Predicate10 at z2
  unfold B6412DirectRaw.Predicate11 at z3
  unfold B6412DirectRaw.Predicate13 at z4
  unfold B6412DirectRaw.Predicate14 at z5
  unfold B6412DirectRaw.Predicate15 at z6
  unfold B6412DirectRaw.Predicate17 at z7
  unfold B6412DirectRaw.Predicate18 at z8
  unfold B6412DirectRaw.Predicate2 at z9
  unfold B6412DirectRaw.Predicate20 at z10
  unfold B6412DirectRaw.Predicate21 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold P702 at z15
  unfold P716 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_6_3 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate10 at z1
  unfold B6412DirectRaw.Predicate11 at z2
  unfold B6412DirectRaw.Predicate13 at z3
  unfold B6412DirectRaw.Predicate14 at z4
  unfold B6412DirectRaw.Predicate15 at z5
  unfold B6412DirectRaw.Predicate17 at z6
  unfold B6412DirectRaw.Predicate18 at z7
  unfold B6412DirectRaw.Predicate2 at z8
  unfold B6412DirectRaw.Predicate20 at z9
  unfold B6412DirectRaw.Predicate26 at z10
  unfold B6412DirectRaw.Predicate30 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_6_4 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate10 at z1
  unfold B6412DirectRaw.Predicate11 at z2
  unfold B6412DirectRaw.Predicate13 at z3
  unfold B6412DirectRaw.Predicate14 at z4
  unfold B6412DirectRaw.Predicate15 at z5
  unfold B6412DirectRaw.Predicate17 at z6
  unfold B6412DirectRaw.Predicate18 at z7
  unfold B6412DirectRaw.Predicate2 at z8
  unfold B6412DirectRaw.Predicate20 at z9
  unfold B6412DirectRaw.Predicate27 at z10
  unfold B6412DirectRaw.Predicate30 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold B6412DirectRaw.Predicate9 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_6_5 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate30 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate10 at z1
  unfold B6412DirectRaw.Predicate11 at z2
  unfold B6412DirectRaw.Predicate12 at z3
  unfold B6412DirectRaw.Predicate13 at z4
  unfold B6412DirectRaw.Predicate14 at z5
  unfold B6412DirectRaw.Predicate15 at z6
  unfold B6412DirectRaw.Predicate17 at z7
  unfold B6412DirectRaw.Predicate18 at z8
  unfold B6412DirectRaw.Predicate2 at z9
  unfold B6412DirectRaw.Predicate21 at z10
  unfold B6412DirectRaw.Predicate28 at z11
  unfold B6412DirectRaw.Predicate30 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_6_6 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate30 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate11 at z1
  unfold B6412DirectRaw.Predicate12 at z2
  unfold B6412DirectRaw.Predicate13 at z3
  unfold B6412DirectRaw.Predicate14 at z4
  unfold B6412DirectRaw.Predicate15 at z5
  unfold B6412DirectRaw.Predicate17 at z6
  unfold B6412DirectRaw.Predicate18 at z7
  unfold B6412DirectRaw.Predicate2 at z8
  unfold B6412DirectRaw.Predicate22 at z9
  unfold B6412DirectRaw.Predicate26 at z10
  unfold B6412DirectRaw.Predicate28 at z11
  unfold B6412DirectRaw.Predicate30 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_6_7 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate11 at z1
  unfold B6412DirectRaw.Predicate12 at z2
  unfold B6412DirectRaw.Predicate13 at z3
  unfold B6412DirectRaw.Predicate16 at z4
  unfold B6412DirectRaw.Predicate17 at z5
  unfold B6412DirectRaw.Predicate18 at z6
  unfold B6412DirectRaw.Predicate2 at z7
  unfold B6412DirectRaw.Predicate23 at z8
  unfold B6412DirectRaw.Predicate25 at z9
  unfold B6412DirectRaw.Predicate28 at z10
  unfold B6412DirectRaw.Predicate30 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_6_8 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate11 at z1
  unfold B6412DirectRaw.Predicate12 at z2
  unfold B6412DirectRaw.Predicate13 at z3
  unfold B6412DirectRaw.Predicate16 at z4
  unfold B6412DirectRaw.Predicate17 at z5
  unfold B6412DirectRaw.Predicate18 at z6
  unfold B6412DirectRaw.Predicate2 at z7
  unfold B6412DirectRaw.Predicate24 at z8
  unfold B6412DirectRaw.Predicate25 at z9
  unfold B6412DirectRaw.Predicate28 at z10
  unfold B6412DirectRaw.Predicate30 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_6_9 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate30 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate10 at z1
  unfold B6412DirectRaw.Predicate11 at z2
  unfold B6412DirectRaw.Predicate12 at z3
  unfold B6412DirectRaw.Predicate13 at z4
  unfold B6412DirectRaw.Predicate14 at z5
  unfold B6412DirectRaw.Predicate15 at z6
  unfold B6412DirectRaw.Predicate17 at z7
  unfold B6412DirectRaw.Predicate18 at z8
  unfold B6412DirectRaw.Predicate2 at z9
  unfold B6412DirectRaw.Predicate27 at z10
  unfold B6412DirectRaw.Predicate28 at z11
  unfold B6412DirectRaw.Predicate30 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold B6412DirectRaw.Predicate9 at z17
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_6_10 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate1 x) (z2 : B6412DirectRaw.Predicate10 x) (z3 : B6412DirectRaw.Predicate11 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate20 x) (z11 : B6412DirectRaw.Predicate26 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : P702 x) (z16 : P716 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate1 at z1
  unfold B6412DirectRaw.Predicate10 at z2
  unfold B6412DirectRaw.Predicate11 at z3
  unfold B6412DirectRaw.Predicate13 at z4
  unfold B6412DirectRaw.Predicate14 at z5
  unfold B6412DirectRaw.Predicate15 at z6
  unfold B6412DirectRaw.Predicate17 at z7
  unfold B6412DirectRaw.Predicate18 at z8
  unfold B6412DirectRaw.Predicate2 at z9
  unfold B6412DirectRaw.Predicate20 at z10
  unfold B6412DirectRaw.Predicate26 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold P702 at z15
  unfold P716 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_6_11 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate1 x) (z2 : B6412DirectRaw.Predicate10 x) (z3 : B6412DirectRaw.Predicate11 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate20 x) (z11 : B6412DirectRaw.Predicate27 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : B6412DirectRaw.Predicate9 x) (z16 : P702 x) (z17 : P716 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate1 at z1
  unfold B6412DirectRaw.Predicate10 at z2
  unfold B6412DirectRaw.Predicate11 at z3
  unfold B6412DirectRaw.Predicate13 at z4
  unfold B6412DirectRaw.Predicate14 at z5
  unfold B6412DirectRaw.Predicate15 at z6
  unfold B6412DirectRaw.Predicate17 at z7
  unfold B6412DirectRaw.Predicate18 at z8
  unfold B6412DirectRaw.Predicate2 at z9
  unfold B6412DirectRaw.Predicate20 at z10
  unfold B6412DirectRaw.Predicate27 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold B6412DirectRaw.Predicate9 at z15
  unfold P702 at z16
  unfold P716 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_6_12 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate1 x) (z2 : B6412DirectRaw.Predicate10 x) (z3 : B6412DirectRaw.Predicate11 x) (z4 : B6412DirectRaw.Predicate12 x) (z5 : B6412DirectRaw.Predicate13 x) (z6 : B6412DirectRaw.Predicate14 x) (z7 : B6412DirectRaw.Predicate15 x) (z8 : B6412DirectRaw.Predicate17 x) (z9 : B6412DirectRaw.Predicate18 x) (z10 : B6412DirectRaw.Predicate2 x) (z11 : B6412DirectRaw.Predicate21 x) (z12 : B6412DirectRaw.Predicate28 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P716 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate1 at z1
  unfold B6412DirectRaw.Predicate10 at z2
  unfold B6412DirectRaw.Predicate11 at z3
  unfold B6412DirectRaw.Predicate12 at z4
  unfold B6412DirectRaw.Predicate13 at z5
  unfold B6412DirectRaw.Predicate14 at z6
  unfold B6412DirectRaw.Predicate15 at z7
  unfold B6412DirectRaw.Predicate17 at z8
  unfold B6412DirectRaw.Predicate18 at z9
  unfold B6412DirectRaw.Predicate2 at z10
  unfold B6412DirectRaw.Predicate21 at z11
  unfold B6412DirectRaw.Predicate28 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold P702 at z16
  unfold P716 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_6_13 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate1 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate22 x) (z11 : B6412DirectRaw.Predicate26 x) (z12 : B6412DirectRaw.Predicate28 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P716 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate1 at z1
  unfold B6412DirectRaw.Predicate11 at z2
  unfold B6412DirectRaw.Predicate12 at z3
  unfold B6412DirectRaw.Predicate13 at z4
  unfold B6412DirectRaw.Predicate14 at z5
  unfold B6412DirectRaw.Predicate15 at z6
  unfold B6412DirectRaw.Predicate17 at z7
  unfold B6412DirectRaw.Predicate18 at z8
  unfold B6412DirectRaw.Predicate2 at z9
  unfold B6412DirectRaw.Predicate22 at z10
  unfold B6412DirectRaw.Predicate26 at z11
  unfold B6412DirectRaw.Predicate28 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold P702 at z16
  unfold P716 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_6_14 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate11 at z1
  unfold B6412DirectRaw.Predicate12 at z2
  unfold B6412DirectRaw.Predicate13 at z3
  unfold B6412DirectRaw.Predicate16 at z4
  unfold B6412DirectRaw.Predicate17 at z5
  unfold B6412DirectRaw.Predicate18 at z6
  unfold B6412DirectRaw.Predicate2 at z7
  unfold B6412DirectRaw.Predicate23 at z8
  unfold B6412DirectRaw.Predicate25 at z9
  unfold B6412DirectRaw.Predicate28 at z10
  unfold B6412DirectRaw.Predicate30 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_6_15 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate11 at z1
  unfold B6412DirectRaw.Predicate12 at z2
  unfold B6412DirectRaw.Predicate13 at z3
  unfold B6412DirectRaw.Predicate16 at z4
  unfold B6412DirectRaw.Predicate17 at z5
  unfold B6412DirectRaw.Predicate18 at z6
  unfold B6412DirectRaw.Predicate2 at z7
  unfold B6412DirectRaw.Predicate24 at z8
  unfold B6412DirectRaw.Predicate25 at z9
  unfold B6412DirectRaw.Predicate28 at z10
  unfold B6412DirectRaw.Predicate30 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_6_16 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate30 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate10 at z1
  unfold B6412DirectRaw.Predicate11 at z2
  unfold B6412DirectRaw.Predicate12 at z3
  unfold B6412DirectRaw.Predicate13 at z4
  unfold B6412DirectRaw.Predicate14 at z5
  unfold B6412DirectRaw.Predicate15 at z6
  unfold B6412DirectRaw.Predicate17 at z7
  unfold B6412DirectRaw.Predicate18 at z8
  unfold B6412DirectRaw.Predicate2 at z9
  unfold B6412DirectRaw.Predicate27 at z10
  unfold B6412DirectRaw.Predicate28 at z11
  unfold B6412DirectRaw.Predicate30 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold B6412DirectRaw.Predicate9 at z17
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_6_17 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate1 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate16 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate23 x) (z10 : B6412DirectRaw.Predicate25 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : P702 x) (z16 : P716 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate1 at z1
  unfold B6412DirectRaw.Predicate11 at z2
  unfold B6412DirectRaw.Predicate12 at z3
  unfold B6412DirectRaw.Predicate13 at z4
  unfold B6412DirectRaw.Predicate16 at z5
  unfold B6412DirectRaw.Predicate17 at z6
  unfold B6412DirectRaw.Predicate18 at z7
  unfold B6412DirectRaw.Predicate2 at z8
  unfold B6412DirectRaw.Predicate23 at z9
  unfold B6412DirectRaw.Predicate25 at z10
  unfold B6412DirectRaw.Predicate28 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold P702 at z15
  unfold P716 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_6_18 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate1 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate16 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate24 x) (z10 : B6412DirectRaw.Predicate25 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : P702 x) (z16 : P716 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate1 at z1
  unfold B6412DirectRaw.Predicate11 at z2
  unfold B6412DirectRaw.Predicate12 at z3
  unfold B6412DirectRaw.Predicate13 at z4
  unfold B6412DirectRaw.Predicate16 at z5
  unfold B6412DirectRaw.Predicate17 at z6
  unfold B6412DirectRaw.Predicate18 at z7
  unfold B6412DirectRaw.Predicate2 at z8
  unfold B6412DirectRaw.Predicate24 at z9
  unfold B6412DirectRaw.Predicate25 at z10
  unfold B6412DirectRaw.Predicate28 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold P702 at z15
  unfold P716 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_6_19 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate1 x) (z2 : B6412DirectRaw.Predicate10 x) (z3 : B6412DirectRaw.Predicate11 x) (z4 : B6412DirectRaw.Predicate12 x) (z5 : B6412DirectRaw.Predicate13 x) (z6 : B6412DirectRaw.Predicate14 x) (z7 : B6412DirectRaw.Predicate15 x) (z8 : B6412DirectRaw.Predicate17 x) (z9 : B6412DirectRaw.Predicate18 x) (z10 : B6412DirectRaw.Predicate2 x) (z11 : B6412DirectRaw.Predicate27 x) (z12 : B6412DirectRaw.Predicate28 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : P702 x) (z18 : P716 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate1 at z1
  unfold B6412DirectRaw.Predicate10 at z2
  unfold B6412DirectRaw.Predicate11 at z3
  unfold B6412DirectRaw.Predicate12 at z4
  unfold B6412DirectRaw.Predicate13 at z5
  unfold B6412DirectRaw.Predicate14 at z6
  unfold B6412DirectRaw.Predicate15 at z7
  unfold B6412DirectRaw.Predicate17 at z8
  unfold B6412DirectRaw.Predicate18 at z9
  unfold B6412DirectRaw.Predicate2 at z10
  unfold B6412DirectRaw.Predicate27 at z11
  unfold B6412DirectRaw.Predicate28 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold B6412DirectRaw.Predicate9 at z16
  unfold P702 at z17
  unfold P716 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

theorem close_6 (x : ℕ→ℚ) (src : B6412DirectRaw.NativeRows x)
    (p0 : BetaKernel.Table.alphaNonzeroCross6412.PriceFailure x)
    (p1 : B6412DirectRaw.CompanionUpper x) (p2 : B6412DirectRaw.FourthUpper x)
    (p3 : B6412DirectRaw.PolarUpper x) (p4 : B6412DirectRaw.SecondPlaneUpper x)
    (p5 : B6412DirectRaw.PriceFailure x) (a100 : P100 x) (a702 : P702 x) : ¬P716 x := by
  intro hsh
  rcases p5 with v5|v5|v5|v5|v5|v5
  · exact cert_6_0 x v5 src.row2 src.row4 src.row6 src.row7 a100
  · exact cert_6_1 x src.row2 v5 src.row4 src.row5 src.row6 src.row7 a100
  · rcases p0 with v0|v0|v0|v0|v0|v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_6_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_3 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_6_4 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
      · rcases p2 with v2|v2|v2
        · exact cert_6_5 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · rcases p3 with v3|v3
          · exact cert_6_6 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
          · rcases p4 with v4|v4
            · exact cert_6_7 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
            · exact cert_6_8 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_6_9 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_6_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_6_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_6_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_6_14 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
            · exact cert_6_15 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_6_16 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_6_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_6_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_6_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_6_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_6_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_6_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_6_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_6_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_6_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_6_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_6_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_6_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_6_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_6_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_6_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_6_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_6_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_6_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_6_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_6_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
  · rcases p0 with v0|v0|v0|v0|v0|v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_6_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_6_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_6_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_6_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_6_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_6_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_6_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_6_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_6_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_6_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_6_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_6_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_6_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_6_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_6_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_6_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_6_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_6_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_6_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_6_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_6_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_6_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_6_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_6_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_6_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_6_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_6_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_6_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_6_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_6_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
  · rcases p0 with v0|v0|v0|v0|v0|v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_6_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_6_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_6_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_6_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_6_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_6_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_6_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_6_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_6_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_6_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_6_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_6_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_6_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_6_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_6_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_6_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_6_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_6_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_6_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_6_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_6_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_6_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_6_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_6_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_6_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_6_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_6_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_6_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_6_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_6_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
  · rcases p0 with v0|v0|v0|v0|v0|v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_6_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_6_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_6_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_6_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_6_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_6_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_6_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_6_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_6_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_6_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_6_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_6_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_6_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_6_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_6_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_6_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_6_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_6_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_6_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_6_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_6_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_6_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_6_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_6_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_6_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_6_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_6_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_6_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_6_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_6_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_6_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh

private theorem cert_7_0 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate19 x) (z1 : B6412DirectRaw.Predicate2 x) (z2 : B6412DirectRaw.Predicate4 x) (z3 : B6412DirectRaw.Predicate6 x) (z4 : B6412DirectRaw.Predicate7 x) (z5 : P100 x) : False := by
  unfold B6412DirectRaw.Predicate19 at z0
  unfold B6412DirectRaw.Predicate2 at z1
  unfold B6412DirectRaw.Predicate4 at z2
  unfold B6412DirectRaw.Predicate6 at z3
  unfold B6412DirectRaw.Predicate7 at z4
  unfold P100 at z5
  linarith only [z0, z1, z2, z3, z4, z5]

private theorem cert_7_1 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate2 x) (z1 : B6412DirectRaw.Predicate29 x) (z2 : B6412DirectRaw.Predicate4 x) (z3 : B6412DirectRaw.Predicate5 x) (z4 : B6412DirectRaw.Predicate6 x) (z5 : B6412DirectRaw.Predicate7 x) (z6 : P100 x) : False := by
  unfold B6412DirectRaw.Predicate2 at z0
  unfold B6412DirectRaw.Predicate29 at z1
  unfold B6412DirectRaw.Predicate4 at z2
  unfold B6412DirectRaw.Predicate5 at z3
  unfold B6412DirectRaw.Predicate6 at z4
  unfold B6412DirectRaw.Predicate7 at z5
  unfold P100 at z6
  linarith only [z0, z1, z2, z3, z4, z5, z6]

private theorem cert_7_2 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate1 x) (z2 : B6412DirectRaw.Predicate10 x) (z3 : B6412DirectRaw.Predicate11 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate20 x) (z11 : B6412DirectRaw.Predicate21 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : P702 x) (z16 : P717 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate1 at z1
  unfold B6412DirectRaw.Predicate10 at z2
  unfold B6412DirectRaw.Predicate11 at z3
  unfold B6412DirectRaw.Predicate13 at z4
  unfold B6412DirectRaw.Predicate14 at z5
  unfold B6412DirectRaw.Predicate15 at z6
  unfold B6412DirectRaw.Predicate17 at z7
  unfold B6412DirectRaw.Predicate18 at z8
  unfold B6412DirectRaw.Predicate2 at z9
  unfold B6412DirectRaw.Predicate20 at z10
  unfold B6412DirectRaw.Predicate21 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold P702 at z15
  unfold P717 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_7_3 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate10 at z1
  unfold B6412DirectRaw.Predicate11 at z2
  unfold B6412DirectRaw.Predicate13 at z3
  unfold B6412DirectRaw.Predicate14 at z4
  unfold B6412DirectRaw.Predicate15 at z5
  unfold B6412DirectRaw.Predicate17 at z6
  unfold B6412DirectRaw.Predicate18 at z7
  unfold B6412DirectRaw.Predicate2 at z8
  unfold B6412DirectRaw.Predicate20 at z9
  unfold B6412DirectRaw.Predicate26 at z10
  unfold B6412DirectRaw.Predicate30 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_7_4 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate10 at z1
  unfold B6412DirectRaw.Predicate11 at z2
  unfold B6412DirectRaw.Predicate13 at z3
  unfold B6412DirectRaw.Predicate14 at z4
  unfold B6412DirectRaw.Predicate15 at z5
  unfold B6412DirectRaw.Predicate17 at z6
  unfold B6412DirectRaw.Predicate18 at z7
  unfold B6412DirectRaw.Predicate2 at z8
  unfold B6412DirectRaw.Predicate20 at z9
  unfold B6412DirectRaw.Predicate27 at z10
  unfold B6412DirectRaw.Predicate30 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold B6412DirectRaw.Predicate9 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_7_5 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate30 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate10 at z1
  unfold B6412DirectRaw.Predicate11 at z2
  unfold B6412DirectRaw.Predicate12 at z3
  unfold B6412DirectRaw.Predicate13 at z4
  unfold B6412DirectRaw.Predicate14 at z5
  unfold B6412DirectRaw.Predicate15 at z6
  unfold B6412DirectRaw.Predicate17 at z7
  unfold B6412DirectRaw.Predicate18 at z8
  unfold B6412DirectRaw.Predicate2 at z9
  unfold B6412DirectRaw.Predicate21 at z10
  unfold B6412DirectRaw.Predicate28 at z11
  unfold B6412DirectRaw.Predicate30 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_7_6 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate30 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate11 at z1
  unfold B6412DirectRaw.Predicate12 at z2
  unfold B6412DirectRaw.Predicate13 at z3
  unfold B6412DirectRaw.Predicate14 at z4
  unfold B6412DirectRaw.Predicate15 at z5
  unfold B6412DirectRaw.Predicate17 at z6
  unfold B6412DirectRaw.Predicate18 at z7
  unfold B6412DirectRaw.Predicate2 at z8
  unfold B6412DirectRaw.Predicate22 at z9
  unfold B6412DirectRaw.Predicate26 at z10
  unfold B6412DirectRaw.Predicate28 at z11
  unfold B6412DirectRaw.Predicate30 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_7_7 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate11 at z1
  unfold B6412DirectRaw.Predicate12 at z2
  unfold B6412DirectRaw.Predicate13 at z3
  unfold B6412DirectRaw.Predicate16 at z4
  unfold B6412DirectRaw.Predicate17 at z5
  unfold B6412DirectRaw.Predicate18 at z6
  unfold B6412DirectRaw.Predicate2 at z7
  unfold B6412DirectRaw.Predicate23 at z8
  unfold B6412DirectRaw.Predicate25 at z9
  unfold B6412DirectRaw.Predicate28 at z10
  unfold B6412DirectRaw.Predicate30 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_7_8 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate11 at z1
  unfold B6412DirectRaw.Predicate12 at z2
  unfold B6412DirectRaw.Predicate13 at z3
  unfold B6412DirectRaw.Predicate16 at z4
  unfold B6412DirectRaw.Predicate17 at z5
  unfold B6412DirectRaw.Predicate18 at z6
  unfold B6412DirectRaw.Predicate2 at z7
  unfold B6412DirectRaw.Predicate24 at z8
  unfold B6412DirectRaw.Predicate25 at z9
  unfold B6412DirectRaw.Predicate28 at z10
  unfold B6412DirectRaw.Predicate30 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_7_9 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate30 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate10 at z1
  unfold B6412DirectRaw.Predicate11 at z2
  unfold B6412DirectRaw.Predicate12 at z3
  unfold B6412DirectRaw.Predicate13 at z4
  unfold B6412DirectRaw.Predicate14 at z5
  unfold B6412DirectRaw.Predicate15 at z6
  unfold B6412DirectRaw.Predicate17 at z7
  unfold B6412DirectRaw.Predicate18 at z8
  unfold B6412DirectRaw.Predicate2 at z9
  unfold B6412DirectRaw.Predicate27 at z10
  unfold B6412DirectRaw.Predicate28 at z11
  unfold B6412DirectRaw.Predicate30 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold B6412DirectRaw.Predicate9 at z17
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_7_10 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate1 x) (z2 : B6412DirectRaw.Predicate10 x) (z3 : B6412DirectRaw.Predicate11 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate20 x) (z11 : B6412DirectRaw.Predicate26 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : P702 x) (z16 : P717 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate1 at z1
  unfold B6412DirectRaw.Predicate10 at z2
  unfold B6412DirectRaw.Predicate11 at z3
  unfold B6412DirectRaw.Predicate13 at z4
  unfold B6412DirectRaw.Predicate14 at z5
  unfold B6412DirectRaw.Predicate15 at z6
  unfold B6412DirectRaw.Predicate17 at z7
  unfold B6412DirectRaw.Predicate18 at z8
  unfold B6412DirectRaw.Predicate2 at z9
  unfold B6412DirectRaw.Predicate20 at z10
  unfold B6412DirectRaw.Predicate26 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold P702 at z15
  unfold P717 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_7_11 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate1 x) (z2 : B6412DirectRaw.Predicate10 x) (z3 : B6412DirectRaw.Predicate11 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate20 x) (z11 : B6412DirectRaw.Predicate27 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : B6412DirectRaw.Predicate9 x) (z16 : P702 x) (z17 : P717 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate1 at z1
  unfold B6412DirectRaw.Predicate10 at z2
  unfold B6412DirectRaw.Predicate11 at z3
  unfold B6412DirectRaw.Predicate13 at z4
  unfold B6412DirectRaw.Predicate14 at z5
  unfold B6412DirectRaw.Predicate15 at z6
  unfold B6412DirectRaw.Predicate17 at z7
  unfold B6412DirectRaw.Predicate18 at z8
  unfold B6412DirectRaw.Predicate2 at z9
  unfold B6412DirectRaw.Predicate20 at z10
  unfold B6412DirectRaw.Predicate27 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold B6412DirectRaw.Predicate9 at z15
  unfold P702 at z16
  unfold P717 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_7_12 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate1 x) (z2 : B6412DirectRaw.Predicate10 x) (z3 : B6412DirectRaw.Predicate11 x) (z4 : B6412DirectRaw.Predicate12 x) (z5 : B6412DirectRaw.Predicate13 x) (z6 : B6412DirectRaw.Predicate14 x) (z7 : B6412DirectRaw.Predicate15 x) (z8 : B6412DirectRaw.Predicate17 x) (z9 : B6412DirectRaw.Predicate18 x) (z10 : B6412DirectRaw.Predicate2 x) (z11 : B6412DirectRaw.Predicate21 x) (z12 : B6412DirectRaw.Predicate28 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P717 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate1 at z1
  unfold B6412DirectRaw.Predicate10 at z2
  unfold B6412DirectRaw.Predicate11 at z3
  unfold B6412DirectRaw.Predicate12 at z4
  unfold B6412DirectRaw.Predicate13 at z5
  unfold B6412DirectRaw.Predicate14 at z6
  unfold B6412DirectRaw.Predicate15 at z7
  unfold B6412DirectRaw.Predicate17 at z8
  unfold B6412DirectRaw.Predicate18 at z9
  unfold B6412DirectRaw.Predicate2 at z10
  unfold B6412DirectRaw.Predicate21 at z11
  unfold B6412DirectRaw.Predicate28 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold P702 at z16
  unfold P717 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_7_13 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate1 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate22 x) (z11 : B6412DirectRaw.Predicate26 x) (z12 : B6412DirectRaw.Predicate28 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P717 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate1 at z1
  unfold B6412DirectRaw.Predicate11 at z2
  unfold B6412DirectRaw.Predicate12 at z3
  unfold B6412DirectRaw.Predicate13 at z4
  unfold B6412DirectRaw.Predicate14 at z5
  unfold B6412DirectRaw.Predicate15 at z6
  unfold B6412DirectRaw.Predicate17 at z7
  unfold B6412DirectRaw.Predicate18 at z8
  unfold B6412DirectRaw.Predicate2 at z9
  unfold B6412DirectRaw.Predicate22 at z10
  unfold B6412DirectRaw.Predicate26 at z11
  unfold B6412DirectRaw.Predicate28 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold P702 at z16
  unfold P717 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_7_14 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate11 at z1
  unfold B6412DirectRaw.Predicate12 at z2
  unfold B6412DirectRaw.Predicate13 at z3
  unfold B6412DirectRaw.Predicate16 at z4
  unfold B6412DirectRaw.Predicate17 at z5
  unfold B6412DirectRaw.Predicate18 at z6
  unfold B6412DirectRaw.Predicate2 at z7
  unfold B6412DirectRaw.Predicate23 at z8
  unfold B6412DirectRaw.Predicate25 at z9
  unfold B6412DirectRaw.Predicate28 at z10
  unfold B6412DirectRaw.Predicate30 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_7_15 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate11 at z1
  unfold B6412DirectRaw.Predicate12 at z2
  unfold B6412DirectRaw.Predicate13 at z3
  unfold B6412DirectRaw.Predicate16 at z4
  unfold B6412DirectRaw.Predicate17 at z5
  unfold B6412DirectRaw.Predicate18 at z6
  unfold B6412DirectRaw.Predicate2 at z7
  unfold B6412DirectRaw.Predicate24 at z8
  unfold B6412DirectRaw.Predicate25 at z9
  unfold B6412DirectRaw.Predicate28 at z10
  unfold B6412DirectRaw.Predicate30 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_7_16 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate30 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate10 at z1
  unfold B6412DirectRaw.Predicate11 at z2
  unfold B6412DirectRaw.Predicate12 at z3
  unfold B6412DirectRaw.Predicate13 at z4
  unfold B6412DirectRaw.Predicate14 at z5
  unfold B6412DirectRaw.Predicate15 at z6
  unfold B6412DirectRaw.Predicate17 at z7
  unfold B6412DirectRaw.Predicate18 at z8
  unfold B6412DirectRaw.Predicate2 at z9
  unfold B6412DirectRaw.Predicate27 at z10
  unfold B6412DirectRaw.Predicate28 at z11
  unfold B6412DirectRaw.Predicate30 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold B6412DirectRaw.Predicate9 at z17
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_7_17 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate1 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate16 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate23 x) (z10 : B6412DirectRaw.Predicate25 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : P702 x) (z16 : P717 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate1 at z1
  unfold B6412DirectRaw.Predicate11 at z2
  unfold B6412DirectRaw.Predicate12 at z3
  unfold B6412DirectRaw.Predicate13 at z4
  unfold B6412DirectRaw.Predicate16 at z5
  unfold B6412DirectRaw.Predicate17 at z6
  unfold B6412DirectRaw.Predicate18 at z7
  unfold B6412DirectRaw.Predicate2 at z8
  unfold B6412DirectRaw.Predicate23 at z9
  unfold B6412DirectRaw.Predicate25 at z10
  unfold B6412DirectRaw.Predicate28 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold P702 at z15
  unfold P717 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_7_18 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate1 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate16 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate24 x) (z10 : B6412DirectRaw.Predicate25 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : P702 x) (z16 : P717 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate1 at z1
  unfold B6412DirectRaw.Predicate11 at z2
  unfold B6412DirectRaw.Predicate12 at z3
  unfold B6412DirectRaw.Predicate13 at z4
  unfold B6412DirectRaw.Predicate16 at z5
  unfold B6412DirectRaw.Predicate17 at z6
  unfold B6412DirectRaw.Predicate18 at z7
  unfold B6412DirectRaw.Predicate2 at z8
  unfold B6412DirectRaw.Predicate24 at z9
  unfold B6412DirectRaw.Predicate25 at z10
  unfold B6412DirectRaw.Predicate28 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold P702 at z15
  unfold P717 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_7_19 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate1 x) (z2 : B6412DirectRaw.Predicate10 x) (z3 : B6412DirectRaw.Predicate11 x) (z4 : B6412DirectRaw.Predicate12 x) (z5 : B6412DirectRaw.Predicate13 x) (z6 : B6412DirectRaw.Predicate14 x) (z7 : B6412DirectRaw.Predicate15 x) (z8 : B6412DirectRaw.Predicate17 x) (z9 : B6412DirectRaw.Predicate18 x) (z10 : B6412DirectRaw.Predicate2 x) (z11 : B6412DirectRaw.Predicate27 x) (z12 : B6412DirectRaw.Predicate28 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : P702 x) (z18 : P717 x) : False := by
  unfold B6412DirectRaw.Predicate0 at z0
  unfold B6412DirectRaw.Predicate1 at z1
  unfold B6412DirectRaw.Predicate10 at z2
  unfold B6412DirectRaw.Predicate11 at z3
  unfold B6412DirectRaw.Predicate12 at z4
  unfold B6412DirectRaw.Predicate13 at z5
  unfold B6412DirectRaw.Predicate14 at z6
  unfold B6412DirectRaw.Predicate15 at z7
  unfold B6412DirectRaw.Predicate17 at z8
  unfold B6412DirectRaw.Predicate18 at z9
  unfold B6412DirectRaw.Predicate2 at z10
  unfold B6412DirectRaw.Predicate27 at z11
  unfold B6412DirectRaw.Predicate28 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold B6412DirectRaw.Predicate9 at z16
  unfold P702 at z17
  unfold P717 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

theorem close_7 (x : ℕ→ℚ) (src : B6412DirectRaw.NativeRows x)
    (p0 : BetaKernel.Table.alphaNonzeroCross6412.PriceFailure x)
    (p1 : B6412DirectRaw.CompanionUpper x) (p2 : B6412DirectRaw.FourthUpper x)
    (p3 : B6412DirectRaw.PolarUpper x) (p4 : B6412DirectRaw.SecondPlaneUpper x)
    (p5 : B6412DirectRaw.PriceFailure x) (a100 : P100 x) (a702 : P702 x) : ¬P717 x := by
  intro hsh
  rcases p5 with v5|v5|v5|v5|v5|v5
  · exact cert_7_0 x v5 src.row2 src.row4 src.row6 src.row7 a100
  · exact cert_7_1 x src.row2 v5 src.row4 src.row5 src.row6 src.row7 a100
  · rcases p0 with v0|v0|v0|v0|v0|v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_7_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_3 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_7_4 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
      · rcases p2 with v2|v2|v2
        · exact cert_7_5 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · rcases p3 with v3|v3
          · exact cert_7_6 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
          · rcases p4 with v4|v4
            · exact cert_7_7 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
            · exact cert_7_8 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_7_9 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_7_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_7_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_7_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_7_14 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
            · exact cert_7_15 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_7_16 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_7_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_7_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_7_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_7_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_7_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_7_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_7_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_7_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_7_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_7_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_7_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_7_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_7_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_7_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_7_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_7_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_7_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_7_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_7_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_7_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
  · rcases p0 with v0|v0|v0|v0|v0|v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_7_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_7_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_7_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_7_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_7_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_7_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_7_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_7_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_7_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_7_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_7_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_7_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_7_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_7_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_7_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_7_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_7_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_7_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_7_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_7_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_7_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_7_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_7_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_7_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_7_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_7_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_7_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_7_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_7_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_7_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
  · rcases p0 with v0|v0|v0|v0|v0|v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_7_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_7_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_7_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_7_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_7_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_7_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_7_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_7_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_7_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_7_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_7_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_7_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_7_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_7_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_7_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_7_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_7_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_7_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_7_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_7_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_7_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_7_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_7_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_7_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_7_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_7_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_7_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_7_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_7_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_7_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
  · rcases p0 with v0|v0|v0|v0|v0|v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_7_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_7_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_7_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_7_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_7_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_7_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_7_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_7_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_7_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_7_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_7_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_7_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_7_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_7_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_7_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_7_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_7_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_7_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_7_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_7_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_7_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_7_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_7_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_7_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_7_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_7_2 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_10 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_11 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_7_12 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_7_13 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_7_17 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
            · exact cert_7_18 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row6 src.row8 a702 hsh
        · exact cert_7_19 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row6 src.row8 src.row9 a702 hsh

end ProximityPrize.SubmissionBinaryLower.CrossDirect6412
