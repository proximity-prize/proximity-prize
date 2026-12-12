import ProximityPrize.SubmissionBinaryLower.CrossDirectDefs
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.CrossDirect6412
set_option autoImplicit false
private theorem cert_0_0 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate19 x) (z1 : B6412DirectRaw.Predicate2 x) (z2 : B6412DirectRaw.Predicate4 x) (z3 : B6412DirectRaw.Predicate6 x) (z4 : B6412DirectRaw.Predicate7 x) (z5 : P100 x) : False := by
  unfold B6412DirectRaw.Predicate19 at z0
  unfold B6412DirectRaw.Predicate2 at z1
  unfold B6412DirectRaw.Predicate4 at z2
  unfold B6412DirectRaw.Predicate6 at z3
  unfold B6412DirectRaw.Predicate7 at z4
  unfold P100 at z5
  linarith only [z0, z1, z2, z3, z4, z5]

private theorem cert_0_1 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate2 x) (z1 : B6412DirectRaw.Predicate29 x) (z2 : B6412DirectRaw.Predicate4 x) (z3 : B6412DirectRaw.Predicate5 x) (z4 : B6412DirectRaw.Predicate6 x) (z5 : B6412DirectRaw.Predicate7 x) (z6 : P100 x) : False := by
  unfold B6412DirectRaw.Predicate2 at z0
  unfold B6412DirectRaw.Predicate29 at z1
  unfold B6412DirectRaw.Predicate4 at z2
  unfold B6412DirectRaw.Predicate5 at z3
  unfold B6412DirectRaw.Predicate6 at z4
  unfold B6412DirectRaw.Predicate7 at z5
  unfold P100 at z6
  linarith only [z0, z1, z2, z3, z4, z5, z6]

private theorem cert_0_2 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate21 at z10
  unfold B6412DirectRaw.Predicate30 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_0_3 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_0_4 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_0_5 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate30 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_0_6 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate30 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_0_7 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_0_8 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_0_9 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate30 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_0_10 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate21 at z10
  unfold B6412DirectRaw.Predicate30 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_0_11 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_0_12 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_0_13 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate30 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_0_14 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate30 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_0_15 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_0_16 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_0_17 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate30 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_0_18 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : BetaKernel.Table.alphaNonzeroCross6412.Predicate27 x) (z16 : P702 x) (z17 : P710 x) : False := by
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
  unfold B6412DirectRaw.Predicate21 at z10
  unfold B6412DirectRaw.Predicate4 at z11
  unfold B6412DirectRaw.Predicate5 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate27 at z15
  unfold P702 at z16
  unfold P710 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_0_19 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : BetaKernel.Table.alphaNonzeroCross6412.Predicate27 x) (z16 : P702 x) (z17 : P710 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z11
  unfold B6412DirectRaw.Predicate5 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate27 at z15
  unfold P702 at z16
  unfold P710 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_0_20 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : B6412DirectRaw.Predicate9 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate27 x) (z17 : P702 x) (z18 : P710 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z11
  unfold B6412DirectRaw.Predicate5 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold B6412DirectRaw.Predicate9 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate27 at z16
  unfold P702 at z17
  unfold P710 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_0_21 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate27 x) (z17 : P702 x) (z18 : P710 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate27 at z16
  unfold P702 at z17
  unfold P710 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_0_22 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate27 x) (z17 : P702 x) (z18 : P710 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate27 at z16
  unfold P702 at z17
  unfold P710 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_0_23 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : BetaKernel.Table.alphaNonzeroCross6412.Predicate27 x) (z16 : P702 x) (z17 : P710 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z11
  unfold B6412DirectRaw.Predicate5 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate27 at z15
  unfold P702 at z16
  unfold P710 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_0_24 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : BetaKernel.Table.alphaNonzeroCross6412.Predicate27 x) (z16 : P702 x) (z17 : P710 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z11
  unfold B6412DirectRaw.Predicate5 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate27 at z15
  unfold P702 at z16
  unfold P710 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_0_25 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate27 x) (z18 : P702 x) (z19 : P710 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold B6412DirectRaw.Predicate9 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate27 at z17
  unfold P702 at z18
  unfold P710 at z19
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19]

private theorem cert_0_26 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : BetaKernel.Table.alphaNonzeroCross6412.Predicate28 x) (z16 : P702 x) (z17 : P710 x) : False := by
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
  unfold B6412DirectRaw.Predicate21 at z10
  unfold B6412DirectRaw.Predicate4 at z11
  unfold B6412DirectRaw.Predicate5 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate28 at z15
  unfold P702 at z16
  unfold P710 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_0_27 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : BetaKernel.Table.alphaNonzeroCross6412.Predicate28 x) (z16 : P702 x) (z17 : P710 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z11
  unfold B6412DirectRaw.Predicate5 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate28 at z15
  unfold P702 at z16
  unfold P710 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_0_28 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : B6412DirectRaw.Predicate9 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate28 x) (z17 : P702 x) (z18 : P710 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z11
  unfold B6412DirectRaw.Predicate5 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold B6412DirectRaw.Predicate9 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate28 at z16
  unfold P702 at z17
  unfold P710 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_0_29 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate28 x) (z17 : P702 x) (z18 : P710 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate28 at z16
  unfold P702 at z17
  unfold P710 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_0_30 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate28 x) (z17 : P702 x) (z18 : P710 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate28 at z16
  unfold P702 at z17
  unfold P710 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_0_31 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : BetaKernel.Table.alphaNonzeroCross6412.Predicate28 x) (z16 : P702 x) (z17 : P710 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z11
  unfold B6412DirectRaw.Predicate5 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate28 at z15
  unfold P702 at z16
  unfold P710 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_0_32 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : BetaKernel.Table.alphaNonzeroCross6412.Predicate28 x) (z16 : P702 x) (z17 : P710 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z11
  unfold B6412DirectRaw.Predicate5 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate28 at z15
  unfold P702 at z16
  unfold P710 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_0_33 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate28 x) (z18 : P702 x) (z19 : P710 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold B6412DirectRaw.Predicate9 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate28 at z17
  unfold P702 at z18
  unfold P710 at z19
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19]

private theorem cert_0_34 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : BetaKernel.Table.alphaNonzeroCross6412.Predicate29 x) (z16 : P702 x) (z17 : P710 x) : False := by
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
  unfold B6412DirectRaw.Predicate21 at z10
  unfold B6412DirectRaw.Predicate4 at z11
  unfold B6412DirectRaw.Predicate5 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate29 at z15
  unfold P702 at z16
  unfold P710 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_0_35 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : BetaKernel.Table.alphaNonzeroCross6412.Predicate29 x) (z16 : P702 x) (z17 : P710 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z11
  unfold B6412DirectRaw.Predicate5 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate29 at z15
  unfold P702 at z16
  unfold P710 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_0_36 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : B6412DirectRaw.Predicate9 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate29 x) (z17 : P702 x) (z18 : P710 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z11
  unfold B6412DirectRaw.Predicate5 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold B6412DirectRaw.Predicate9 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate29 at z16
  unfold P702 at z17
  unfold P710 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_0_37 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate29 x) (z17 : P702 x) (z18 : P710 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate29 at z16
  unfold P702 at z17
  unfold P710 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_0_38 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate29 x) (z17 : P702 x) (z18 : P710 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate29 at z16
  unfold P702 at z17
  unfold P710 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_0_39 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : BetaKernel.Table.alphaNonzeroCross6412.Predicate29 x) (z16 : P702 x) (z17 : P710 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z11
  unfold B6412DirectRaw.Predicate5 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate29 at z15
  unfold P702 at z16
  unfold P710 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_0_40 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : BetaKernel.Table.alphaNonzeroCross6412.Predicate29 x) (z16 : P702 x) (z17 : P710 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z11
  unfold B6412DirectRaw.Predicate5 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate29 at z15
  unfold P702 at z16
  unfold P710 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_0_41 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate29 x) (z18 : P702 x) (z19 : P710 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold B6412DirectRaw.Predicate9 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate29 at z17
  unfold P702 at z18
  unfold P710 at z19
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19]

private theorem cert_0_42 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : BetaKernel.Table.alphaNonzeroCross6412.Predicate30 x) (z16 : P702 x) (z17 : P710 x) : False := by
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
  unfold B6412DirectRaw.Predicate21 at z10
  unfold B6412DirectRaw.Predicate4 at z11
  unfold B6412DirectRaw.Predicate5 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate30 at z15
  unfold P702 at z16
  unfold P710 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_0_43 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : BetaKernel.Table.alphaNonzeroCross6412.Predicate30 x) (z16 : P702 x) (z17 : P710 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z11
  unfold B6412DirectRaw.Predicate5 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate30 at z15
  unfold P702 at z16
  unfold P710 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_0_44 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : B6412DirectRaw.Predicate9 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate30 x) (z17 : P702 x) (z18 : P710 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z11
  unfold B6412DirectRaw.Predicate5 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold B6412DirectRaw.Predicate9 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate30 at z16
  unfold P702 at z17
  unfold P710 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_0_45 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate30 x) (z17 : P702 x) (z18 : P710 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate30 at z16
  unfold P702 at z17
  unfold P710 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_0_46 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate30 x) (z17 : P702 x) (z18 : P710 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate30 at z16
  unfold P702 at z17
  unfold P710 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_0_47 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : BetaKernel.Table.alphaNonzeroCross6412.Predicate30 x) (z16 : P702 x) (z17 : P710 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z11
  unfold B6412DirectRaw.Predicate5 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate30 at z15
  unfold P702 at z16
  unfold P710 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_0_48 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : BetaKernel.Table.alphaNonzeroCross6412.Predicate30 x) (z16 : P702 x) (z17 : P710 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z11
  unfold B6412DirectRaw.Predicate5 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate30 at z15
  unfold P702 at z16
  unfold P710 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_0_49 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate30 x) (z18 : P702 x) (z19 : P710 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold B6412DirectRaw.Predicate9 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate30 at z17
  unfold P702 at z18
  unfold P710 at z19
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19]

private theorem cert_0_50 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate21 at z10
  unfold B6412DirectRaw.Predicate31 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_0_51 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate31 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_0_52 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate31 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold B6412DirectRaw.Predicate9 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_0_53 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate31 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate31 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_0_54 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate31 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate31 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_0_55 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate31 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_0_56 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate31 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_0_57 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate31 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate31 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold B6412DirectRaw.Predicate9 at z17
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_0_58 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate21 at z10
  unfold B6412DirectRaw.Predicate31 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_0_59 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate31 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_0_60 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate31 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold B6412DirectRaw.Predicate9 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_0_61 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate31 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) (z18 : P702 x) (z19 : P710 x) : False := by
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
  unfold B6412DirectRaw.Predicate31 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z17
  unfold P702 at z18
  unfold P710 at z19
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19]

private theorem cert_0_62 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate31 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate31 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_0_63 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate31 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_0_64 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate31 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_0_65 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate31 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate31 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold B6412DirectRaw.Predicate9 at z17
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_0_66 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate21 at z10
  unfold B6412DirectRaw.Predicate32 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_0_67 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate32 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_0_68 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate32 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold B6412DirectRaw.Predicate9 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_0_69 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate32 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate32 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_0_70 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate32 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate32 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_0_71 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate32 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_0_72 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate32 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_0_73 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate32 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate32 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold B6412DirectRaw.Predicate9 at z17
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_0_74 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate21 at z10
  unfold B6412DirectRaw.Predicate32 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_0_75 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate32 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_0_76 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate32 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold B6412DirectRaw.Predicate9 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_0_77 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate32 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate32 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_0_78 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate32 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate32 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_0_79 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate32 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_0_80 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate32 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_0_81 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate32 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate32 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold B6412DirectRaw.Predicate9 at z17
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_0_82 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate21 at z10
  unfold B6412DirectRaw.Predicate33 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_0_83 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate1 x) (z2 : B6412DirectRaw.Predicate10 x) (z3 : B6412DirectRaw.Predicate11 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate20 x) (z11 : B6412DirectRaw.Predicate26 x) (z12 : B6412DirectRaw.Predicate3 x) (z13 : B6412DirectRaw.Predicate33 x) (z14 : B6412DirectRaw.Predicate4 x) (z15 : B6412DirectRaw.Predicate5 x) (z16 : B6412DirectRaw.Predicate6 x) (z17 : B6412DirectRaw.Predicate8 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate3 at z12
  unfold B6412DirectRaw.Predicate33 at z13
  unfold B6412DirectRaw.Predicate4 at z14
  unfold B6412DirectRaw.Predicate5 at z15
  unfold B6412DirectRaw.Predicate6 at z16
  unfold B6412DirectRaw.Predicate8 at z17
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_0_84 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate33 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold B6412DirectRaw.Predicate9 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_0_85 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate33 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate33 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_0_86 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate33 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate33 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_0_87 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate33 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_0_88 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate33 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_0_89 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate33 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate33 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold B6412DirectRaw.Predicate9 at z17
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_0_90 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate21 at z10
  unfold B6412DirectRaw.Predicate33 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_0_91 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate33 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_0_92 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate33 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold B6412DirectRaw.Predicate9 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_0_93 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate33 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate33 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_0_94 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate33 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate33 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_0_95 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate33 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_0_96 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate33 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_0_97 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate33 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate33 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold B6412DirectRaw.Predicate9 at z17
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

theorem close_0 (x : ℕ→ℚ) (src : B6412DirectRaw.NativeRows x)
    (p0 : BetaKernel.Table.alphaNonzeroCross6412.PriceFailure x)
    (p1 : B6412DirectRaw.CompanionUpper x) (p2 : B6412DirectRaw.FourthUpper x)
    (p3 : B6412DirectRaw.PolarUpper x) (p4 : B6412DirectRaw.SecondPlaneUpper x)
    (p5 : B6412DirectRaw.PriceFailure x) (a100 : P100 x) (a702 : P702 x) : ¬P710 x := by
  intro hsh
  rcases p5 with v5|v5|v5|v5|v5|v5
  · exact cert_0_0 x v5 src.row2 src.row4 src.row6 src.row7 a100
  · exact cert_0_1 x src.row2 v5 src.row4 src.row5 src.row6 src.row7 a100
  · rcases p0 with v0|v0|v0|v0|v0|v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_0_2 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_0_3 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_0_4 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
      · rcases p2 with v2|v2|v2
        · exact cert_0_5 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · rcases p3 with v3|v3
          · exact cert_0_6 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
          · rcases p4 with v4|v4
            · exact cert_0_7 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
            · exact cert_0_8 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_0_9 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_0_10 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_0_11 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_0_12 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
      · rcases p2 with v2|v2|v2
        · exact cert_0_13 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · rcases p3 with v3|v3
          · exact cert_0_14 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
          · rcases p4 with v4|v4
            · exact cert_0_15 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
            · exact cert_0_16 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_0_17 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_0_18 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_0_19 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_0_20 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_0_21 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_0_22 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_0_23 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
            · exact cert_0_24 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_0_25 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_0_26 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_0_27 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_0_28 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_0_29 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_0_30 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_0_31 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
            · exact cert_0_32 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_0_33 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_0_34 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_0_35 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_0_36 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_0_37 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_0_38 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_0_39 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
            · exact cert_0_40 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_0_41 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_0_42 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_0_43 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_0_44 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_0_45 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_0_46 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_0_47 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
            · exact cert_0_48 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_0_49 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
  · rcases p0 with v0|v0|v0|v0|v0|v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_0_50 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_0_51 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_0_52 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
      · rcases p2 with v2|v2|v2
        · exact cert_0_53 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · rcases p3 with v3|v3
          · exact cert_0_54 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
          · rcases p4 with v4|v4
            · exact cert_0_55 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
            · exact cert_0_56 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_0_57 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_0_58 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_0_59 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_0_60 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
      · rcases p2 with v2|v2|v2
        · exact cert_0_61 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_0_62 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
          · rcases p4 with v4|v4
            · exact cert_0_63 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
            · exact cert_0_64 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_0_65 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_0_18 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_0_19 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_0_20 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_0_21 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_0_22 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_0_23 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
            · exact cert_0_24 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_0_25 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_0_26 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_0_27 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_0_28 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_0_29 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_0_30 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_0_31 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
            · exact cert_0_32 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_0_33 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_0_34 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_0_35 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_0_36 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_0_37 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_0_38 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_0_39 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
            · exact cert_0_40 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_0_41 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_0_42 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_0_43 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_0_44 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_0_45 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_0_46 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_0_47 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
            · exact cert_0_48 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_0_49 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
  · rcases p0 with v0|v0|v0|v0|v0|v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_0_66 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_0_67 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_0_68 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
      · rcases p2 with v2|v2|v2
        · exact cert_0_69 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · rcases p3 with v3|v3
          · exact cert_0_70 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
          · rcases p4 with v4|v4
            · exact cert_0_71 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
            · exact cert_0_72 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_0_73 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_0_74 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_0_75 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_0_76 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
      · rcases p2 with v2|v2|v2
        · exact cert_0_77 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · rcases p3 with v3|v3
          · exact cert_0_78 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
          · rcases p4 with v4|v4
            · exact cert_0_79 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
            · exact cert_0_80 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_0_81 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_0_18 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_0_19 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_0_20 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_0_21 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_0_22 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_0_23 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
            · exact cert_0_24 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_0_25 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_0_26 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_0_27 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_0_28 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_0_29 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_0_30 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_0_31 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
            · exact cert_0_32 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_0_33 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_0_34 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_0_35 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_0_36 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_0_37 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_0_38 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_0_39 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
            · exact cert_0_40 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_0_41 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_0_42 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_0_43 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_0_44 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_0_45 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_0_46 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_0_47 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
            · exact cert_0_48 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_0_49 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
  · rcases p0 with v0|v0|v0|v0|v0|v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_0_82 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_0_83 x src.row0 src.row1 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row3 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_0_84 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
      · rcases p2 with v2|v2|v2
        · exact cert_0_85 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · rcases p3 with v3|v3
          · exact cert_0_86 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
          · rcases p4 with v4|v4
            · exact cert_0_87 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
            · exact cert_0_88 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_0_89 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_0_90 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_0_91 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_0_92 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
      · rcases p2 with v2|v2|v2
        · exact cert_0_93 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · rcases p3 with v3|v3
          · exact cert_0_94 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
          · rcases p4 with v4|v4
            · exact cert_0_95 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
            · exact cert_0_96 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_0_97 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_0_18 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_0_19 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_0_20 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_0_21 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_0_22 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_0_23 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
            · exact cert_0_24 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_0_25 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_0_26 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_0_27 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_0_28 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_0_29 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_0_30 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_0_31 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
            · exact cert_0_32 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_0_33 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_0_34 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_0_35 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_0_36 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_0_37 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_0_38 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_0_39 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
            · exact cert_0_40 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_0_41 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_0_42 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_0_43 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_0_44 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_0_45 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_0_46 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_0_47 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
            · exact cert_0_48 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_0_49 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh

private theorem cert_1_0 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate19 x) (z1 : B6412DirectRaw.Predicate2 x) (z2 : B6412DirectRaw.Predicate4 x) (z3 : B6412DirectRaw.Predicate6 x) (z4 : B6412DirectRaw.Predicate7 x) (z5 : P100 x) : False := by
  unfold B6412DirectRaw.Predicate19 at z0
  unfold B6412DirectRaw.Predicate2 at z1
  unfold B6412DirectRaw.Predicate4 at z2
  unfold B6412DirectRaw.Predicate6 at z3
  unfold B6412DirectRaw.Predicate7 at z4
  unfold P100 at z5
  linarith only [z0, z1, z2, z3, z4, z5]

private theorem cert_1_1 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate2 x) (z1 : B6412DirectRaw.Predicate29 x) (z2 : B6412DirectRaw.Predicate4 x) (z3 : B6412DirectRaw.Predicate5 x) (z4 : B6412DirectRaw.Predicate6 x) (z5 : B6412DirectRaw.Predicate7 x) (z6 : P100 x) : False := by
  unfold B6412DirectRaw.Predicate2 at z0
  unfold B6412DirectRaw.Predicate29 at z1
  unfold B6412DirectRaw.Predicate4 at z2
  unfold B6412DirectRaw.Predicate5 at z3
  unfold B6412DirectRaw.Predicate6 at z4
  unfold B6412DirectRaw.Predicate7 at z5
  unfold P100 at z6
  linarith only [z0, z1, z2, z3, z4, z5, z6]

private theorem cert_1_2 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate21 at z10
  unfold B6412DirectRaw.Predicate30 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_1_3 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_1_4 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_1_5 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate30 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_1_6 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate30 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_1_7 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_1_8 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_1_9 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate30 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_1_10 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate21 at z10
  unfold B6412DirectRaw.Predicate30 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_1_11 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_1_12 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_1_13 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate30 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_1_14 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate30 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_1_15 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_1_16 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_1_17 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate30 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_1_18 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : BetaKernel.Table.alphaNonzeroCross6412.Predicate27 x) (z16 : P702 x) (z17 : P711 x) : False := by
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
  unfold B6412DirectRaw.Predicate21 at z10
  unfold B6412DirectRaw.Predicate4 at z11
  unfold B6412DirectRaw.Predicate5 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate27 at z15
  unfold P702 at z16
  unfold P711 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_1_19 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : BetaKernel.Table.alphaNonzeroCross6412.Predicate27 x) (z16 : P702 x) (z17 : P711 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z11
  unfold B6412DirectRaw.Predicate5 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate27 at z15
  unfold P702 at z16
  unfold P711 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_1_20 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : B6412DirectRaw.Predicate9 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate27 x) (z17 : P702 x) (z18 : P711 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z11
  unfold B6412DirectRaw.Predicate5 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold B6412DirectRaw.Predicate9 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate27 at z16
  unfold P702 at z17
  unfold P711 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_1_21 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate27 x) (z17 : P702 x) (z18 : P711 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate27 at z16
  unfold P702 at z17
  unfold P711 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_1_22 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate27 x) (z17 : P702 x) (z18 : P711 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate27 at z16
  unfold P702 at z17
  unfold P711 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_1_23 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : BetaKernel.Table.alphaNonzeroCross6412.Predicate27 x) (z16 : P702 x) (z17 : P711 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z11
  unfold B6412DirectRaw.Predicate5 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate27 at z15
  unfold P702 at z16
  unfold P711 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_1_24 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : BetaKernel.Table.alphaNonzeroCross6412.Predicate27 x) (z16 : P702 x) (z17 : P711 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z11
  unfold B6412DirectRaw.Predicate5 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate27 at z15
  unfold P702 at z16
  unfold P711 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_1_25 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate27 x) (z18 : P702 x) (z19 : P711 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold B6412DirectRaw.Predicate9 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate27 at z17
  unfold P702 at z18
  unfold P711 at z19
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19]

private theorem cert_1_26 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : BetaKernel.Table.alphaNonzeroCross6412.Predicate28 x) (z16 : P702 x) (z17 : P711 x) : False := by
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
  unfold B6412DirectRaw.Predicate21 at z10
  unfold B6412DirectRaw.Predicate4 at z11
  unfold B6412DirectRaw.Predicate5 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate28 at z15
  unfold P702 at z16
  unfold P711 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_1_27 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : BetaKernel.Table.alphaNonzeroCross6412.Predicate28 x) (z16 : P702 x) (z17 : P711 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z11
  unfold B6412DirectRaw.Predicate5 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate28 at z15
  unfold P702 at z16
  unfold P711 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_1_28 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : B6412DirectRaw.Predicate9 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate28 x) (z17 : P702 x) (z18 : P711 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z11
  unfold B6412DirectRaw.Predicate5 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold B6412DirectRaw.Predicate9 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate28 at z16
  unfold P702 at z17
  unfold P711 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_1_29 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate28 x) (z17 : P702 x) (z18 : P711 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate28 at z16
  unfold P702 at z17
  unfold P711 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_1_30 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate28 x) (z17 : P702 x) (z18 : P711 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate28 at z16
  unfold P702 at z17
  unfold P711 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_1_31 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : BetaKernel.Table.alphaNonzeroCross6412.Predicate28 x) (z16 : P702 x) (z17 : P711 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z11
  unfold B6412DirectRaw.Predicate5 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate28 at z15
  unfold P702 at z16
  unfold P711 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_1_32 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : BetaKernel.Table.alphaNonzeroCross6412.Predicate28 x) (z16 : P702 x) (z17 : P711 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z11
  unfold B6412DirectRaw.Predicate5 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate28 at z15
  unfold P702 at z16
  unfold P711 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_1_33 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate28 x) (z18 : P702 x) (z19 : P711 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold B6412DirectRaw.Predicate9 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate28 at z17
  unfold P702 at z18
  unfold P711 at z19
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19]

private theorem cert_1_34 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : BetaKernel.Table.alphaNonzeroCross6412.Predicate29 x) (z16 : P702 x) (z17 : P711 x) : False := by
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
  unfold B6412DirectRaw.Predicate21 at z10
  unfold B6412DirectRaw.Predicate4 at z11
  unfold B6412DirectRaw.Predicate5 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate29 at z15
  unfold P702 at z16
  unfold P711 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_1_35 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : BetaKernel.Table.alphaNonzeroCross6412.Predicate29 x) (z16 : P702 x) (z17 : P711 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z11
  unfold B6412DirectRaw.Predicate5 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate29 at z15
  unfold P702 at z16
  unfold P711 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_1_36 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : B6412DirectRaw.Predicate9 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate29 x) (z17 : P702 x) (z18 : P711 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z11
  unfold B6412DirectRaw.Predicate5 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold B6412DirectRaw.Predicate9 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate29 at z16
  unfold P702 at z17
  unfold P711 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_1_37 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate29 x) (z17 : P702 x) (z18 : P711 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate29 at z16
  unfold P702 at z17
  unfold P711 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_1_38 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate29 x) (z17 : P702 x) (z18 : P711 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate29 at z16
  unfold P702 at z17
  unfold P711 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_1_39 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : BetaKernel.Table.alphaNonzeroCross6412.Predicate29 x) (z16 : P702 x) (z17 : P711 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z11
  unfold B6412DirectRaw.Predicate5 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate29 at z15
  unfold P702 at z16
  unfold P711 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_1_40 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : BetaKernel.Table.alphaNonzeroCross6412.Predicate29 x) (z16 : P702 x) (z17 : P711 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z11
  unfold B6412DirectRaw.Predicate5 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate29 at z15
  unfold P702 at z16
  unfold P711 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_1_41 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate29 x) (z18 : P702 x) (z19 : P711 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold B6412DirectRaw.Predicate9 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate29 at z17
  unfold P702 at z18
  unfold P711 at z19
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19]

private theorem cert_1_42 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : BetaKernel.Table.alphaNonzeroCross6412.Predicate30 x) (z16 : P702 x) (z17 : P711 x) : False := by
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
  unfold B6412DirectRaw.Predicate21 at z10
  unfold B6412DirectRaw.Predicate4 at z11
  unfold B6412DirectRaw.Predicate5 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate30 at z15
  unfold P702 at z16
  unfold P711 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_1_43 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : BetaKernel.Table.alphaNonzeroCross6412.Predicate30 x) (z16 : P702 x) (z17 : P711 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z11
  unfold B6412DirectRaw.Predicate5 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate30 at z15
  unfold P702 at z16
  unfold P711 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_1_44 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : B6412DirectRaw.Predicate9 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate30 x) (z17 : P702 x) (z18 : P711 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z11
  unfold B6412DirectRaw.Predicate5 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold B6412DirectRaw.Predicate9 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate30 at z16
  unfold P702 at z17
  unfold P711 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_1_45 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate30 x) (z17 : P702 x) (z18 : P711 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate30 at z16
  unfold P702 at z17
  unfold P711 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_1_46 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate30 x) (z17 : P702 x) (z18 : P711 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate30 at z16
  unfold P702 at z17
  unfold P711 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_1_47 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : BetaKernel.Table.alphaNonzeroCross6412.Predicate30 x) (z16 : P702 x) (z17 : P711 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z11
  unfold B6412DirectRaw.Predicate5 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate30 at z15
  unfold P702 at z16
  unfold P711 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_1_48 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : BetaKernel.Table.alphaNonzeroCross6412.Predicate30 x) (z16 : P702 x) (z17 : P711 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z11
  unfold B6412DirectRaw.Predicate5 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate30 at z15
  unfold P702 at z16
  unfold P711 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_1_49 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate30 x) (z18 : P702 x) (z19 : P711 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold B6412DirectRaw.Predicate9 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate30 at z17
  unfold P702 at z18
  unfold P711 at z19
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19]

private theorem cert_1_50 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate21 at z10
  unfold B6412DirectRaw.Predicate31 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_1_51 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate31 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_1_52 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate31 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold B6412DirectRaw.Predicate9 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_1_53 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate31 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate31 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_1_54 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate31 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate31 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_1_55 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate31 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_1_56 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate31 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_1_57 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate31 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate31 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold B6412DirectRaw.Predicate9 at z17
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_1_58 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate21 at z10
  unfold B6412DirectRaw.Predicate31 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_1_59 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate31 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_1_60 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate31 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold B6412DirectRaw.Predicate9 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_1_61 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate31 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate31 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_1_62 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate31 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate31 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_1_63 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate31 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_1_64 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate31 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_1_65 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate31 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate31 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold B6412DirectRaw.Predicate9 at z17
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_1_66 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate21 at z10
  unfold B6412DirectRaw.Predicate32 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_1_67 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate32 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_1_68 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate32 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold B6412DirectRaw.Predicate9 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_1_69 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate32 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate32 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_1_70 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate32 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate32 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_1_71 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate32 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_1_72 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate32 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_1_73 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate32 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate32 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold B6412DirectRaw.Predicate9 at z17
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_1_74 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate21 at z10
  unfold B6412DirectRaw.Predicate32 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_1_75 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate32 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_1_76 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate32 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold B6412DirectRaw.Predicate9 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_1_77 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate32 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate32 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_1_78 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate32 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate32 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_1_79 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate32 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_1_80 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate32 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_1_81 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate32 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate32 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold B6412DirectRaw.Predicate9 at z17
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_1_82 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate21 at z10
  unfold B6412DirectRaw.Predicate33 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_1_83 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate33 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_1_84 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate33 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold B6412DirectRaw.Predicate9 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_1_85 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate33 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate33 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_1_86 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate33 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate33 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_1_87 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate33 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_1_88 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate33 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_1_89 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate33 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate33 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold B6412DirectRaw.Predicate9 at z17
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_1_90 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate21 at z10
  unfold B6412DirectRaw.Predicate33 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_1_91 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate33 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_1_92 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate33 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold B6412DirectRaw.Predicate9 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_1_93 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate33 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate33 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_1_94 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate33 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate33 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_1_95 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate33 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_1_96 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate33 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_1_97 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate33 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate33 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold B6412DirectRaw.Predicate9 at z17
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

theorem close_1 (x : ℕ→ℚ) (src : B6412DirectRaw.NativeRows x)
    (p0 : BetaKernel.Table.alphaNonzeroCross6412.PriceFailure x)
    (p1 : B6412DirectRaw.CompanionUpper x) (p2 : B6412DirectRaw.FourthUpper x)
    (p3 : B6412DirectRaw.PolarUpper x) (p4 : B6412DirectRaw.SecondPlaneUpper x)
    (p5 : B6412DirectRaw.PriceFailure x) (a100 : P100 x) (a702 : P702 x) : ¬P711 x := by
  intro hsh
  rcases p5 with v5|v5|v5|v5|v5|v5
  · exact cert_1_0 x v5 src.row2 src.row4 src.row6 src.row7 a100
  · exact cert_1_1 x src.row2 v5 src.row4 src.row5 src.row6 src.row7 a100
  · rcases p0 with v0|v0|v0|v0|v0|v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_1_2 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_1_3 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_1_4 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
      · rcases p2 with v2|v2|v2
        · exact cert_1_5 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · rcases p3 with v3|v3
          · exact cert_1_6 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
          · rcases p4 with v4|v4
            · exact cert_1_7 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
            · exact cert_1_8 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_1_9 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_1_10 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_1_11 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_1_12 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
      · rcases p2 with v2|v2|v2
        · exact cert_1_13 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · rcases p3 with v3|v3
          · exact cert_1_14 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
          · rcases p4 with v4|v4
            · exact cert_1_15 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
            · exact cert_1_16 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_1_17 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_1_18 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_1_19 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_1_20 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_1_21 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_1_22 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_1_23 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
            · exact cert_1_24 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_1_25 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_1_26 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_1_27 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_1_28 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_1_29 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_1_30 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_1_31 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
            · exact cert_1_32 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_1_33 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_1_34 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_1_35 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_1_36 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_1_37 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_1_38 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_1_39 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
            · exact cert_1_40 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_1_41 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_1_42 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_1_43 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_1_44 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_1_45 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_1_46 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_1_47 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
            · exact cert_1_48 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_1_49 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
  · rcases p0 with v0|v0|v0|v0|v0|v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_1_50 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_1_51 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_1_52 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
      · rcases p2 with v2|v2|v2
        · exact cert_1_53 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · rcases p3 with v3|v3
          · exact cert_1_54 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
          · rcases p4 with v4|v4
            · exact cert_1_55 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
            · exact cert_1_56 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_1_57 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_1_58 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_1_59 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_1_60 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
      · rcases p2 with v2|v2|v2
        · exact cert_1_61 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · rcases p3 with v3|v3
          · exact cert_1_62 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
          · rcases p4 with v4|v4
            · exact cert_1_63 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
            · exact cert_1_64 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_1_65 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_1_18 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_1_19 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_1_20 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_1_21 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_1_22 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_1_23 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
            · exact cert_1_24 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_1_25 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_1_26 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_1_27 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_1_28 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_1_29 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_1_30 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_1_31 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
            · exact cert_1_32 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_1_33 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_1_34 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_1_35 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_1_36 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_1_37 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_1_38 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_1_39 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
            · exact cert_1_40 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_1_41 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_1_42 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_1_43 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_1_44 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_1_45 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_1_46 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_1_47 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
            · exact cert_1_48 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_1_49 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
  · rcases p0 with v0|v0|v0|v0|v0|v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_1_66 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_1_67 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_1_68 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
      · rcases p2 with v2|v2|v2
        · exact cert_1_69 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · rcases p3 with v3|v3
          · exact cert_1_70 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
          · rcases p4 with v4|v4
            · exact cert_1_71 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
            · exact cert_1_72 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_1_73 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_1_74 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_1_75 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_1_76 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
      · rcases p2 with v2|v2|v2
        · exact cert_1_77 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · rcases p3 with v3|v3
          · exact cert_1_78 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
          · rcases p4 with v4|v4
            · exact cert_1_79 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
            · exact cert_1_80 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_1_81 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_1_18 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_1_19 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_1_20 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_1_21 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_1_22 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_1_23 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
            · exact cert_1_24 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_1_25 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_1_26 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_1_27 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_1_28 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_1_29 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_1_30 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_1_31 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
            · exact cert_1_32 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_1_33 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_1_34 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_1_35 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_1_36 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_1_37 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_1_38 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_1_39 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
            · exact cert_1_40 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_1_41 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_1_42 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_1_43 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_1_44 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_1_45 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_1_46 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_1_47 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
            · exact cert_1_48 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_1_49 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
  · rcases p0 with v0|v0|v0|v0|v0|v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_1_82 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_1_83 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_1_84 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
      · rcases p2 with v2|v2|v2
        · exact cert_1_85 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · rcases p3 with v3|v3
          · exact cert_1_86 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
          · rcases p4 with v4|v4
            · exact cert_1_87 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
            · exact cert_1_88 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_1_89 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_1_90 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_1_91 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_1_92 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
      · rcases p2 with v2|v2|v2
        · exact cert_1_93 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · rcases p3 with v3|v3
          · exact cert_1_94 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
          · rcases p4 with v4|v4
            · exact cert_1_95 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
            · exact cert_1_96 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_1_97 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_1_18 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_1_19 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_1_20 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_1_21 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_1_22 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_1_23 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
            · exact cert_1_24 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_1_25 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_1_26 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_1_27 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_1_28 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_1_29 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_1_30 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_1_31 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
            · exact cert_1_32 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_1_33 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_1_34 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_1_35 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_1_36 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_1_37 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_1_38 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_1_39 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
            · exact cert_1_40 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_1_41 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_1_42 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_1_43 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_1_44 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_1_45 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_1_46 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_1_47 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
            · exact cert_1_48 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_1_49 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh

private theorem cert_2_0 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate19 x) (z1 : B6412DirectRaw.Predicate2 x) (z2 : B6412DirectRaw.Predicate4 x) (z3 : B6412DirectRaw.Predicate6 x) (z4 : B6412DirectRaw.Predicate7 x) (z5 : P100 x) : False := by
  unfold B6412DirectRaw.Predicate19 at z0
  unfold B6412DirectRaw.Predicate2 at z1
  unfold B6412DirectRaw.Predicate4 at z2
  unfold B6412DirectRaw.Predicate6 at z3
  unfold B6412DirectRaw.Predicate7 at z4
  unfold P100 at z5
  linarith only [z0, z1, z2, z3, z4, z5]

private theorem cert_2_1 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate2 x) (z1 : B6412DirectRaw.Predicate29 x) (z2 : B6412DirectRaw.Predicate4 x) (z3 : B6412DirectRaw.Predicate5 x) (z4 : B6412DirectRaw.Predicate6 x) (z5 : B6412DirectRaw.Predicate7 x) (z6 : P100 x) : False := by
  unfold B6412DirectRaw.Predicate2 at z0
  unfold B6412DirectRaw.Predicate29 at z1
  unfold B6412DirectRaw.Predicate4 at z2
  unfold B6412DirectRaw.Predicate5 at z3
  unfold B6412DirectRaw.Predicate6 at z4
  unfold B6412DirectRaw.Predicate7 at z5
  unfold P100 at z6
  linarith only [z0, z1, z2, z3, z4, z5, z6]

private theorem cert_2_2 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P712 x) : False := by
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
  unfold B6412DirectRaw.Predicate21 at z10
  unfold B6412DirectRaw.Predicate30 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold P702 at z16
  unfold P712 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_2_3 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_2_4 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_2_5 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate30 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_2_6 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate30 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_2_7 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_2_8 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_2_9 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate30 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_2_10 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P712 x) : False := by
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
  unfold P702 at z16
  unfold P712 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_2_11 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_2_12 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate30 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : P702 x) (z18 : P712 x) : False := by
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
  unfold P702 at z17
  unfold P712 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_2_13 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate30 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : P702 x) (z18 : P712 x) : False := by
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
  unfold P702 at z17
  unfold P712 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_2_14 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P712 x) : False := by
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
  unfold P702 at z16
  unfold P712 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_2_15 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_2_16 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate30 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_2_17 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : B6412DirectRaw.Predicate9 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate27 x) (z17 : P702 x) (z18 : P712 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z11
  unfold B6412DirectRaw.Predicate5 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold B6412DirectRaw.Predicate9 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate27 at z16
  unfold P702 at z17
  unfold P712 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_2_18 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P712 x) : False := by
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
  unfold P702 at z16
  unfold P712 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_2_19 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate27 x) (z18 : P702 x) (z19 : P712 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold B6412DirectRaw.Predicate9 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate27 at z17
  unfold P702 at z18
  unfold P712 at z19
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19]

private theorem cert_2_20 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : P702 x) (z18 : P712 x) : False := by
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
  unfold P702 at z17
  unfold P712 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_2_21 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate30 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : P702 x) (z19 : P712 x) : False := by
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
  unfold P702 at z18
  unfold P712 at z19
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19]

private theorem cert_2_22 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate21 at z10
  unfold B6412DirectRaw.Predicate31 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_2_23 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate31 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_2_24 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate31 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold B6412DirectRaw.Predicate9 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_2_25 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate31 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate31 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_2_26 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate31 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate31 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_2_27 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate31 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_2_28 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate31 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_2_29 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate31 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate31 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold B6412DirectRaw.Predicate9 at z17
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_2_30 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate21 at z10
  unfold B6412DirectRaw.Predicate31 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_2_31 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate31 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_2_32 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate31 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold B6412DirectRaw.Predicate9 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_2_33 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate31 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : P702 x) (z18 : P712 x) : False := by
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
  unfold B6412DirectRaw.Predicate31 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold P702 at z17
  unfold P712 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_2_34 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate1 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate22 x) (z11 : B6412DirectRaw.Predicate26 x) (z12 : B6412DirectRaw.Predicate28 x) (z13 : B6412DirectRaw.Predicate3 x) (z14 : B6412DirectRaw.Predicate31 x) (z15 : B6412DirectRaw.Predicate4 x) (z16 : B6412DirectRaw.Predicate5 x) (z17 : B6412DirectRaw.Predicate6 x) (z18 : B6412DirectRaw.Predicate8 x) (z19 : P702 x) (z20 : P712 x) : False := by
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
  unfold B6412DirectRaw.Predicate3 at z13
  unfold B6412DirectRaw.Predicate31 at z14
  unfold B6412DirectRaw.Predicate4 at z15
  unfold B6412DirectRaw.Predicate5 at z16
  unfold B6412DirectRaw.Predicate6 at z17
  unfold B6412DirectRaw.Predicate8 at z18
  unfold P702 at z19
  unfold P712 at z20
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, z20]

private theorem cert_2_35 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate1 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate16 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate23 x) (z10 : B6412DirectRaw.Predicate25 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate3 x) (z13 : B6412DirectRaw.Predicate31 x) (z14 : B6412DirectRaw.Predicate4 x) (z15 : B6412DirectRaw.Predicate5 x) (z16 : B6412DirectRaw.Predicate6 x) (z17 : B6412DirectRaw.Predicate8 x) (z18 : P702 x) (z19 : P712 x) : False := by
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
  unfold B6412DirectRaw.Predicate3 at z12
  unfold B6412DirectRaw.Predicate31 at z13
  unfold B6412DirectRaw.Predicate4 at z14
  unfold B6412DirectRaw.Predicate5 at z15
  unfold B6412DirectRaw.Predicate6 at z16
  unfold B6412DirectRaw.Predicate8 at z17
  unfold P702 at z18
  unfold P712 at z19
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19]

private theorem cert_2_36 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate1 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate16 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate24 x) (z10 : B6412DirectRaw.Predicate25 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate3 x) (z13 : B6412DirectRaw.Predicate31 x) (z14 : B6412DirectRaw.Predicate4 x) (z15 : B6412DirectRaw.Predicate5 x) (z16 : B6412DirectRaw.Predicate6 x) (z17 : B6412DirectRaw.Predicate8 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate3 at z12
  unfold B6412DirectRaw.Predicate31 at z13
  unfold B6412DirectRaw.Predicate4 at z14
  unfold B6412DirectRaw.Predicate5 at z15
  unfold B6412DirectRaw.Predicate6 at z16
  unfold B6412DirectRaw.Predicate8 at z17
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_2_37 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate1 x) (z2 : B6412DirectRaw.Predicate10 x) (z3 : B6412DirectRaw.Predicate11 x) (z4 : B6412DirectRaw.Predicate12 x) (z5 : B6412DirectRaw.Predicate13 x) (z6 : B6412DirectRaw.Predicate14 x) (z7 : B6412DirectRaw.Predicate15 x) (z8 : B6412DirectRaw.Predicate17 x) (z9 : B6412DirectRaw.Predicate18 x) (z10 : B6412DirectRaw.Predicate2 x) (z11 : B6412DirectRaw.Predicate27 x) (z12 : B6412DirectRaw.Predicate28 x) (z13 : B6412DirectRaw.Predicate3 x) (z14 : B6412DirectRaw.Predicate31 x) (z15 : B6412DirectRaw.Predicate4 x) (z16 : B6412DirectRaw.Predicate5 x) (z17 : B6412DirectRaw.Predicate6 x) (z18 : B6412DirectRaw.Predicate8 x) (z19 : B6412DirectRaw.Predicate9 x) (z20 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate3 at z13
  unfold B6412DirectRaw.Predicate31 at z14
  unfold B6412DirectRaw.Predicate4 at z15
  unfold B6412DirectRaw.Predicate5 at z16
  unfold B6412DirectRaw.Predicate6 at z17
  unfold B6412DirectRaw.Predicate8 at z18
  unfold B6412DirectRaw.Predicate9 at z19
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z20
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, z20]

private theorem cert_2_38 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : BetaKernel.Table.alphaNonzeroCross6412.Predicate27 x) (z16 : P702 x) (z17 : P712 x) : False := by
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
  unfold B6412DirectRaw.Predicate21 at z10
  unfold B6412DirectRaw.Predicate4 at z11
  unfold B6412DirectRaw.Predicate5 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate27 at z15
  unfold P702 at z16
  unfold P712 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_2_39 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : BetaKernel.Table.alphaNonzeroCross6412.Predicate27 x) (z16 : P702 x) (z17 : P712 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z11
  unfold B6412DirectRaw.Predicate5 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate27 at z15
  unfold P702 at z16
  unfold P712 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_2_40 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P712 x) : False := by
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
  unfold B6412DirectRaw.Predicate31 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold P702 at z16
  unfold P712 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_2_41 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P712 x) : False := by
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
  unfold B6412DirectRaw.Predicate21 at z10
  unfold B6412DirectRaw.Predicate31 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold P702 at z16
  unfold P712 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_2_42 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : BetaKernel.Table.alphaNonzeroCross6412.Predicate28 x) (z16 : P702 x) (z17 : P712 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z11
  unfold B6412DirectRaw.Predicate5 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate28 at z15
  unfold P702 at z16
  unfold P712 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_2_43 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : B6412DirectRaw.Predicate9 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate28 x) (z17 : P702 x) (z18 : P712 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z11
  unfold B6412DirectRaw.Predicate5 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold B6412DirectRaw.Predicate9 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate28 at z16
  unfold P702 at z17
  unfold P712 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_2_44 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate31 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : P702 x) (z19 : P712 x) : False := by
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
  unfold B6412DirectRaw.Predicate31 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold B6412DirectRaw.Predicate9 at z17
  unfold P702 at z18
  unfold P712 at z19
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19]

private theorem cert_2_45 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P712 x) : False := by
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
  unfold B6412DirectRaw.Predicate31 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold P702 at z16
  unfold P712 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_2_46 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : B6412DirectRaw.Predicate9 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate29 x) (z17 : P702 x) (z18 : P712 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z11
  unfold B6412DirectRaw.Predicate5 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold B6412DirectRaw.Predicate9 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate29 at z16
  unfold P702 at z17
  unfold P712 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_2_47 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : P702 x) (z18 : P712 x) : False := by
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
  unfold B6412DirectRaw.Predicate31 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold B6412DirectRaw.Predicate9 at z16
  unfold P702 at z17
  unfold P712 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_2_48 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate21 at z10
  unfold B6412DirectRaw.Predicate32 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_2_49 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate32 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_2_50 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate32 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold B6412DirectRaw.Predicate9 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_2_51 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate32 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate32 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_2_52 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate32 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate32 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_2_53 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate32 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_2_54 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate32 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_2_55 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate32 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate32 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold B6412DirectRaw.Predicate9 at z17
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_2_56 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P712 x) : False := by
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
  unfold B6412DirectRaw.Predicate21 at z10
  unfold B6412DirectRaw.Predicate32 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold P702 at z16
  unfold P712 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_2_57 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate32 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_2_58 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate32 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold B6412DirectRaw.Predicate9 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_2_59 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate32 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : P702 x) (z18 : P712 x) : False := by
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
  unfold B6412DirectRaw.Predicate32 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold P702 at z17
  unfold P712 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_2_60 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate32 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : P702 x) (z18 : P712 x) : False := by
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
  unfold B6412DirectRaw.Predicate32 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold P702 at z17
  unfold P712 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_2_61 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P712 x) : False := by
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
  unfold B6412DirectRaw.Predicate32 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold P702 at z16
  unfold P712 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_2_62 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate32 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_2_63 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate32 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate32 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold B6412DirectRaw.Predicate9 at z17
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_2_64 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P712 x) : False := by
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
  unfold B6412DirectRaw.Predicate32 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold P702 at z16
  unfold P712 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_2_65 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate32 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : P702 x) (z19 : P712 x) : False := by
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
  unfold B6412DirectRaw.Predicate32 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold B6412DirectRaw.Predicate9 at z17
  unfold P702 at z18
  unfold P712 at z19
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19]

private theorem cert_2_66 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P712 x) : False := by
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
  unfold B6412DirectRaw.Predicate32 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold P702 at z16
  unfold P712 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_2_67 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : P702 x) (z18 : P712 x) : False := by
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
  unfold B6412DirectRaw.Predicate32 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold B6412DirectRaw.Predicate9 at z16
  unfold P702 at z17
  unfold P712 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_2_68 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate21 at z10
  unfold B6412DirectRaw.Predicate33 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_2_69 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate33 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_2_70 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate33 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold B6412DirectRaw.Predicate9 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_2_71 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate33 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate33 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_2_72 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate33 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate33 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_2_73 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate33 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_2_74 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate33 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_2_75 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate33 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate33 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold B6412DirectRaw.Predicate9 at z17
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_2_76 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P712 x) : False := by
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
  unfold B6412DirectRaw.Predicate21 at z10
  unfold B6412DirectRaw.Predicate33 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold P702 at z16
  unfold P712 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_2_77 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate33 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_2_78 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate33 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold B6412DirectRaw.Predicate9 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_2_79 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate33 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : P702 x) (z18 : P712 x) : False := by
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
  unfold B6412DirectRaw.Predicate33 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold P702 at z17
  unfold P712 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_2_80 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate33 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : P702 x) (z18 : P712 x) : False := by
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
  unfold B6412DirectRaw.Predicate33 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold P702 at z17
  unfold P712 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_2_81 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P712 x) : False := by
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
  unfold B6412DirectRaw.Predicate33 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold P702 at z16
  unfold P712 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_2_82 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate33 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_2_83 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate33 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate33 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold B6412DirectRaw.Predicate9 at z17
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_2_84 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P712 x) : False := by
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
  unfold B6412DirectRaw.Predicate33 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold P702 at z16
  unfold P712 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_2_85 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate33 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : P702 x) (z19 : P712 x) : False := by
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
  unfold B6412DirectRaw.Predicate33 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold B6412DirectRaw.Predicate9 at z17
  unfold P702 at z18
  unfold P712 at z19
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19]

private theorem cert_2_86 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P712 x) : False := by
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
  unfold B6412DirectRaw.Predicate33 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold P702 at z16
  unfold P712 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_2_87 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : P702 x) (z18 : P712 x) : False := by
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
  unfold B6412DirectRaw.Predicate33 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold B6412DirectRaw.Predicate9 at z16
  unfold P702 at z17
  unfold P712 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

theorem close_2 (x : ℕ→ℚ) (src : B6412DirectRaw.NativeRows x)
    (p0 : BetaKernel.Table.alphaNonzeroCross6412.PriceFailure x)
    (p1 : B6412DirectRaw.CompanionUpper x) (p2 : B6412DirectRaw.FourthUpper x)
    (p3 : B6412DirectRaw.PolarUpper x) (p4 : B6412DirectRaw.SecondPlaneUpper x)
    (p5 : B6412DirectRaw.PriceFailure x) (a100 : P100 x) (a702 : P702 x) : ¬P712 x := by
  intro hsh
  rcases p5 with v5|v5|v5|v5|v5|v5
  · exact cert_2_0 x v5 src.row2 src.row4 src.row6 src.row7 a100
  · exact cert_2_1 x src.row2 v5 src.row4 src.row5 src.row6 src.row7 a100
  · rcases p0 with v0|v0|v0|v0|v0|v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_2_2 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_2_3 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_2_4 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
      · rcases p2 with v2|v2|v2
        · exact cert_2_5 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · rcases p3 with v3|v3
          · exact cert_2_6 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
          · rcases p4 with v4|v4
            · exact cert_2_7 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
            · exact cert_2_8 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_2_9 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_2_2 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_2_10 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_2_11 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
      · rcases p2 with v2|v2|v2
        · exact cert_2_12 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_2_13 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_2_14 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_2_15 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_2_16 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_2_2 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_2_10 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_2_17 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_2_12 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_2_13 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_2_14 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_2_18 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_2_19 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_2_2 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_2_10 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_2_20 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_2_12 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_2_13 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_2_14 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_2_18 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_2_21 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_2_2 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_2_10 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_2_20 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_2_12 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_2_13 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_2_14 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_2_18 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_2_21 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_2_2 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_2_10 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_2_20 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_2_12 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_2_13 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_2_14 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_2_18 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_2_21 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
  · rcases p0 with v0|v0|v0|v0|v0|v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_2_22 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_2_23 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_2_24 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
      · rcases p2 with v2|v2|v2
        · exact cert_2_25 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · rcases p3 with v3|v3
          · exact cert_2_26 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
          · rcases p4 with v4|v4
            · exact cert_2_27 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
            · exact cert_2_28 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_2_29 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_2_30 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_2_31 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_2_32 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
      · rcases p2 with v2|v2|v2
        · exact cert_2_33 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_2_34 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_2_35 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_2_36 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_2_37 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_2_38 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_2_39 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_2_17 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_2_33 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_2_34 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_2_35 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_2_40 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_2_19 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_2_41 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_2_42 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_2_43 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_2_33 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_2_34 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_2_35 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_2_40 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_2_44 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_2_41 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_2_45 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_2_46 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_2_33 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_2_34 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_2_35 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_2_40 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_2_44 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_2_41 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_2_45 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_2_47 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_2_33 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_2_34 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_2_35 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_2_40 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_2_44 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
  · rcases p0 with v0|v0|v0|v0|v0|v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_2_48 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_2_49 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_2_50 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
      · rcases p2 with v2|v2|v2
        · exact cert_2_51 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · rcases p3 with v3|v3
          · exact cert_2_52 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
          · rcases p4 with v4|v4
            · exact cert_2_53 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
            · exact cert_2_54 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_2_55 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_2_56 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_2_57 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_2_58 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
      · rcases p2 with v2|v2|v2
        · exact cert_2_59 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_2_60 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_2_61 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_2_62 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_2_63 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_2_38 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_2_39 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_2_17 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_2_59 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_2_60 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_2_61 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_2_64 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_2_19 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_2_56 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_2_42 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_2_43 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_2_59 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_2_60 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_2_61 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_2_64 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_2_65 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_2_56 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_2_66 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_2_46 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_2_59 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_2_60 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_2_61 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_2_64 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_2_65 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_2_56 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_2_66 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_2_67 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_2_59 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_2_60 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_2_61 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_2_64 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_2_65 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
  · rcases p0 with v0|v0|v0|v0|v0|v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_2_68 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_2_69 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_2_70 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
      · rcases p2 with v2|v2|v2
        · exact cert_2_71 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · rcases p3 with v3|v3
          · exact cert_2_72 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
          · rcases p4 with v4|v4
            · exact cert_2_73 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
            · exact cert_2_74 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_2_75 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_2_76 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_2_77 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_2_78 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
      · rcases p2 with v2|v2|v2
        · exact cert_2_79 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_2_80 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_2_81 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_2_82 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_2_83 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_2_38 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_2_39 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_2_17 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_2_79 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_2_80 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_2_81 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_2_84 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_2_19 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_2_76 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_2_42 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_2_43 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_2_79 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_2_80 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_2_81 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_2_84 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_2_85 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_2_76 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_2_86 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_2_46 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_2_79 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_2_80 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_2_81 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_2_84 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_2_85 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_2_76 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_2_86 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_2_87 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_2_79 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_2_80 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_2_81 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_2_84 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_2_85 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh

private theorem cert_3_0 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate19 x) (z1 : B6412DirectRaw.Predicate2 x) (z2 : B6412DirectRaw.Predicate4 x) (z3 : B6412DirectRaw.Predicate6 x) (z4 : B6412DirectRaw.Predicate7 x) (z5 : P100 x) : False := by
  unfold B6412DirectRaw.Predicate19 at z0
  unfold B6412DirectRaw.Predicate2 at z1
  unfold B6412DirectRaw.Predicate4 at z2
  unfold B6412DirectRaw.Predicate6 at z3
  unfold B6412DirectRaw.Predicate7 at z4
  unfold P100 at z5
  linarith only [z0, z1, z2, z3, z4, z5]

private theorem cert_3_1 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate2 x) (z1 : B6412DirectRaw.Predicate29 x) (z2 : B6412DirectRaw.Predicate4 x) (z3 : B6412DirectRaw.Predicate5 x) (z4 : B6412DirectRaw.Predicate6 x) (z5 : B6412DirectRaw.Predicate7 x) (z6 : P100 x) : False := by
  unfold B6412DirectRaw.Predicate2 at z0
  unfold B6412DirectRaw.Predicate29 at z1
  unfold B6412DirectRaw.Predicate4 at z2
  unfold B6412DirectRaw.Predicate5 at z3
  unfold B6412DirectRaw.Predicate6 at z4
  unfold B6412DirectRaw.Predicate7 at z5
  unfold P100 at z6
  linarith only [z0, z1, z2, z3, z4, z5, z6]

private theorem cert_3_2 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P713 x) : False := by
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
  unfold B6412DirectRaw.Predicate21 at z10
  unfold B6412DirectRaw.Predicate30 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold P702 at z16
  unfold P713 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_3_3 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_3_4 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_3_5 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate30 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_3_6 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate30 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_3_7 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_3_8 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_3_9 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate30 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_3_10 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P713 x) : False := by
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
  unfold P702 at z16
  unfold P713 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_3_11 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_3_12 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate30 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : P702 x) (z18 : P713 x) : False := by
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
  unfold P702 at z17
  unfold P713 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_3_13 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate30 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : P702 x) (z18 : P713 x) : False := by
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
  unfold P702 at z17
  unfold P713 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_3_14 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P713 x) : False := by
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
  unfold P702 at z16
  unfold P713 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_3_15 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_3_16 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate30 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_3_17 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : B6412DirectRaw.Predicate9 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate27 x) (z17 : P702 x) (z18 : P713 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z11
  unfold B6412DirectRaw.Predicate5 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold B6412DirectRaw.Predicate9 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate27 at z16
  unfold P702 at z17
  unfold P713 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_3_18 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P713 x) : False := by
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
  unfold P702 at z16
  unfold P713 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_3_19 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate27 x) (z18 : P702 x) (z19 : P713 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold B6412DirectRaw.Predicate9 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate27 at z17
  unfold P702 at z18
  unfold P713 at z19
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19]

private theorem cert_3_20 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : P702 x) (z18 : P713 x) : False := by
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
  unfold P702 at z17
  unfold P713 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_3_21 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate30 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : P702 x) (z19 : P713 x) : False := by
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
  unfold P702 at z18
  unfold P713 at z19
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19]

private theorem cert_3_22 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate21 at z10
  unfold B6412DirectRaw.Predicate31 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_3_23 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate31 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_3_24 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate31 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold B6412DirectRaw.Predicate9 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_3_25 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate31 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate31 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_3_26 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate31 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate31 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_3_27 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate31 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_3_28 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate31 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_3_29 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate31 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate31 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold B6412DirectRaw.Predicate9 at z17
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_3_30 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate21 at z10
  unfold B6412DirectRaw.Predicate31 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_3_31 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate31 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_3_32 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate31 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold B6412DirectRaw.Predicate9 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_3_33 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate31 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : P702 x) (z18 : P713 x) : False := by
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
  unfold B6412DirectRaw.Predicate31 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold P702 at z17
  unfold P713 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_3_34 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate1 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate22 x) (z11 : B6412DirectRaw.Predicate26 x) (z12 : B6412DirectRaw.Predicate28 x) (z13 : B6412DirectRaw.Predicate3 x) (z14 : B6412DirectRaw.Predicate31 x) (z15 : B6412DirectRaw.Predicate4 x) (z16 : B6412DirectRaw.Predicate5 x) (z17 : B6412DirectRaw.Predicate6 x) (z18 : B6412DirectRaw.Predicate8 x) (z19 : P702 x) (z20 : P713 x) : False := by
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
  unfold B6412DirectRaw.Predicate3 at z13
  unfold B6412DirectRaw.Predicate31 at z14
  unfold B6412DirectRaw.Predicate4 at z15
  unfold B6412DirectRaw.Predicate5 at z16
  unfold B6412DirectRaw.Predicate6 at z17
  unfold B6412DirectRaw.Predicate8 at z18
  unfold P702 at z19
  unfold P713 at z20
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, z20]

private theorem cert_3_35 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate1 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate16 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate23 x) (z10 : B6412DirectRaw.Predicate25 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate3 x) (z13 : B6412DirectRaw.Predicate31 x) (z14 : B6412DirectRaw.Predicate4 x) (z15 : B6412DirectRaw.Predicate5 x) (z16 : B6412DirectRaw.Predicate6 x) (z17 : B6412DirectRaw.Predicate8 x) (z18 : P702 x) (z19 : P713 x) : False := by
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
  unfold B6412DirectRaw.Predicate3 at z12
  unfold B6412DirectRaw.Predicate31 at z13
  unfold B6412DirectRaw.Predicate4 at z14
  unfold B6412DirectRaw.Predicate5 at z15
  unfold B6412DirectRaw.Predicate6 at z16
  unfold B6412DirectRaw.Predicate8 at z17
  unfold P702 at z18
  unfold P713 at z19
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19]

private theorem cert_3_36 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate1 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate16 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate24 x) (z10 : B6412DirectRaw.Predicate25 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate3 x) (z13 : B6412DirectRaw.Predicate31 x) (z14 : B6412DirectRaw.Predicate4 x) (z15 : B6412DirectRaw.Predicate5 x) (z16 : B6412DirectRaw.Predicate6 x) (z17 : B6412DirectRaw.Predicate8 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate3 at z12
  unfold B6412DirectRaw.Predicate31 at z13
  unfold B6412DirectRaw.Predicate4 at z14
  unfold B6412DirectRaw.Predicate5 at z15
  unfold B6412DirectRaw.Predicate6 at z16
  unfold B6412DirectRaw.Predicate8 at z17
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_3_37 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate1 x) (z2 : B6412DirectRaw.Predicate10 x) (z3 : B6412DirectRaw.Predicate11 x) (z4 : B6412DirectRaw.Predicate12 x) (z5 : B6412DirectRaw.Predicate13 x) (z6 : B6412DirectRaw.Predicate14 x) (z7 : B6412DirectRaw.Predicate15 x) (z8 : B6412DirectRaw.Predicate17 x) (z9 : B6412DirectRaw.Predicate18 x) (z10 : B6412DirectRaw.Predicate2 x) (z11 : B6412DirectRaw.Predicate27 x) (z12 : B6412DirectRaw.Predicate28 x) (z13 : B6412DirectRaw.Predicate3 x) (z14 : B6412DirectRaw.Predicate31 x) (z15 : B6412DirectRaw.Predicate4 x) (z16 : B6412DirectRaw.Predicate5 x) (z17 : B6412DirectRaw.Predicate6 x) (z18 : B6412DirectRaw.Predicate8 x) (z19 : B6412DirectRaw.Predicate9 x) (z20 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate3 at z13
  unfold B6412DirectRaw.Predicate31 at z14
  unfold B6412DirectRaw.Predicate4 at z15
  unfold B6412DirectRaw.Predicate5 at z16
  unfold B6412DirectRaw.Predicate6 at z17
  unfold B6412DirectRaw.Predicate8 at z18
  unfold B6412DirectRaw.Predicate9 at z19
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z20
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, z20]

private theorem cert_3_38 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : BetaKernel.Table.alphaNonzeroCross6412.Predicate27 x) (z16 : P702 x) (z17 : P713 x) : False := by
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
  unfold B6412DirectRaw.Predicate21 at z10
  unfold B6412DirectRaw.Predicate4 at z11
  unfold B6412DirectRaw.Predicate5 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate27 at z15
  unfold P702 at z16
  unfold P713 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_3_39 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : BetaKernel.Table.alphaNonzeroCross6412.Predicate27 x) (z16 : P702 x) (z17 : P713 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z11
  unfold B6412DirectRaw.Predicate5 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate27 at z15
  unfold P702 at z16
  unfold P713 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_3_40 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P713 x) : False := by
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
  unfold B6412DirectRaw.Predicate31 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold P702 at z16
  unfold P713 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_3_41 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P713 x) : False := by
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
  unfold B6412DirectRaw.Predicate21 at z10
  unfold B6412DirectRaw.Predicate31 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold P702 at z16
  unfold P713 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_3_42 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : BetaKernel.Table.alphaNonzeroCross6412.Predicate28 x) (z16 : P702 x) (z17 : P713 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z11
  unfold B6412DirectRaw.Predicate5 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate28 at z15
  unfold P702 at z16
  unfold P713 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_3_43 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : B6412DirectRaw.Predicate9 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate28 x) (z17 : P702 x) (z18 : P713 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z11
  unfold B6412DirectRaw.Predicate5 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold B6412DirectRaw.Predicate9 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate28 at z16
  unfold P702 at z17
  unfold P713 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_3_44 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate31 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : P702 x) (z19 : P713 x) : False := by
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
  unfold B6412DirectRaw.Predicate31 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold B6412DirectRaw.Predicate9 at z17
  unfold P702 at z18
  unfold P713 at z19
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19]

private theorem cert_3_45 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P713 x) : False := by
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
  unfold B6412DirectRaw.Predicate31 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold P702 at z16
  unfold P713 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_3_46 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : B6412DirectRaw.Predicate9 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate29 x) (z17 : P702 x) (z18 : P713 x) : False := by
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
  unfold B6412DirectRaw.Predicate4 at z11
  unfold B6412DirectRaw.Predicate5 at z12
  unfold B6412DirectRaw.Predicate6 at z13
  unfold B6412DirectRaw.Predicate8 at z14
  unfold B6412DirectRaw.Predicate9 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate29 at z16
  unfold P702 at z17
  unfold P713 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_3_47 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : P702 x) (z18 : P713 x) : False := by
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
  unfold B6412DirectRaw.Predicate31 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold B6412DirectRaw.Predicate9 at z16
  unfold P702 at z17
  unfold P713 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_3_48 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate21 at z10
  unfold B6412DirectRaw.Predicate32 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_3_49 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate32 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_3_50 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate32 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold B6412DirectRaw.Predicate9 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_3_51 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate32 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate32 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_3_52 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate32 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate32 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_3_53 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate32 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_3_54 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate32 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_3_55 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate32 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate32 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold B6412DirectRaw.Predicate9 at z17
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_3_56 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P713 x) : False := by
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
  unfold B6412DirectRaw.Predicate21 at z10
  unfold B6412DirectRaw.Predicate32 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold P702 at z16
  unfold P713 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_3_57 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate32 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_3_58 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate32 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold B6412DirectRaw.Predicate9 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_3_59 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate32 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : P702 x) (z18 : P713 x) : False := by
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
  unfold B6412DirectRaw.Predicate32 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold P702 at z17
  unfold P713 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_3_60 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate32 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : P702 x) (z18 : P713 x) : False := by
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
  unfold B6412DirectRaw.Predicate32 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold P702 at z17
  unfold P713 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_3_61 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P713 x) : False := by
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
  unfold B6412DirectRaw.Predicate32 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold P702 at z16
  unfold P713 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_3_62 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate32 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_3_63 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate32 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate32 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold B6412DirectRaw.Predicate9 at z17
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_3_64 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P713 x) : False := by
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
  unfold B6412DirectRaw.Predicate32 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold P702 at z16
  unfold P713 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_3_65 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate32 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : P702 x) (z19 : P713 x) : False := by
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
  unfold B6412DirectRaw.Predicate32 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold B6412DirectRaw.Predicate9 at z17
  unfold P702 at z18
  unfold P713 at z19
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19]

private theorem cert_3_66 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P713 x) : False := by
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
  unfold B6412DirectRaw.Predicate32 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold P702 at z16
  unfold P713 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_3_67 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : P702 x) (z18 : P713 x) : False := by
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
  unfold B6412DirectRaw.Predicate32 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold B6412DirectRaw.Predicate9 at z16
  unfold P702 at z17
  unfold P713 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_3_68 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate21 at z10
  unfold B6412DirectRaw.Predicate33 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_3_69 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate33 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_3_70 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate33 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold B6412DirectRaw.Predicate9 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_3_71 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate33 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate33 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_3_72 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate33 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate33 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_3_73 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate33 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_3_74 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate33 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_3_75 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate33 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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
  unfold B6412DirectRaw.Predicate33 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold B6412DirectRaw.Predicate9 at z17
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate18 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_3_76 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P713 x) : False := by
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
  unfold B6412DirectRaw.Predicate21 at z10
  unfold B6412DirectRaw.Predicate33 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold P702 at z16
  unfold P713 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_3_77 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate33 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_3_78 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate33 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold B6412DirectRaw.Predicate9 at z16
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_3_79 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate33 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : P702 x) (z18 : P713 x) : False := by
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
  unfold B6412DirectRaw.Predicate33 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold P702 at z17
  unfold P713 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_3_80 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate33 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : P702 x) (z18 : P713 x) : False := by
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
  unfold B6412DirectRaw.Predicate33 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold P702 at z17
  unfold P713 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_3_81 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P713 x) : False := by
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
  unfold B6412DirectRaw.Predicate33 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold P702 at z16
  unfold P713 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_3_82 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate33 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z16
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16]

private theorem cert_3_83 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate33 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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
  unfold B6412DirectRaw.Predicate33 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold B6412DirectRaw.Predicate9 at z17
  unfold BetaKernel.Table.alphaNonzeroCross6412.Predicate26 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_3_84 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P713 x) : False := by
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
  unfold B6412DirectRaw.Predicate33 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold P702 at z16
  unfold P713 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_3_85 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate33 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : P702 x) (z19 : P713 x) : False := by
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
  unfold B6412DirectRaw.Predicate33 at z12
  unfold B6412DirectRaw.Predicate4 at z13
  unfold B6412DirectRaw.Predicate5 at z14
  unfold B6412DirectRaw.Predicate6 at z15
  unfold B6412DirectRaw.Predicate8 at z16
  unfold B6412DirectRaw.Predicate9 at z17
  unfold P702 at z18
  unfold P713 at z19
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19]

private theorem cert_3_86 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P713 x) : False := by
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
  unfold B6412DirectRaw.Predicate33 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold P702 at z16
  unfold P713 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_3_87 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : P702 x) (z18 : P713 x) : False := by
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
  unfold B6412DirectRaw.Predicate33 at z11
  unfold B6412DirectRaw.Predicate4 at z12
  unfold B6412DirectRaw.Predicate5 at z13
  unfold B6412DirectRaw.Predicate6 at z14
  unfold B6412DirectRaw.Predicate8 at z15
  unfold B6412DirectRaw.Predicate9 at z16
  unfold P702 at z17
  unfold P713 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

theorem close_3 (x : ℕ→ℚ) (src : B6412DirectRaw.NativeRows x)
    (p0 : BetaKernel.Table.alphaNonzeroCross6412.PriceFailure x)
    (p1 : B6412DirectRaw.CompanionUpper x) (p2 : B6412DirectRaw.FourthUpper x)
    (p3 : B6412DirectRaw.PolarUpper x) (p4 : B6412DirectRaw.SecondPlaneUpper x)
    (p5 : B6412DirectRaw.PriceFailure x) (a100 : P100 x) (a702 : P702 x) : ¬P713 x := by
  intro hsh
  rcases p5 with v5|v5|v5|v5|v5|v5
  · exact cert_3_0 x v5 src.row2 src.row4 src.row6 src.row7 a100
  · exact cert_3_1 x src.row2 v5 src.row4 src.row5 src.row6 src.row7 a100
  · rcases p0 with v0|v0|v0|v0|v0|v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_3_2 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_3_3 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_3_4 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
      · rcases p2 with v2|v2|v2
        · exact cert_3_5 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · rcases p3 with v3|v3
          · exact cert_3_6 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
          · rcases p4 with v4|v4
            · exact cert_3_7 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
            · exact cert_3_8 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_3_9 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_3_2 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_3_10 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_3_11 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
      · rcases p2 with v2|v2|v2
        · exact cert_3_12 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_3_13 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_3_14 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_3_15 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_3_16 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_3_2 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_3_10 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_3_17 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_3_12 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_3_13 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_3_14 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_3_18 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_3_19 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_3_2 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_3_10 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_3_20 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_3_12 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_3_13 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_3_14 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_3_18 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_3_21 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_3_2 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_3_10 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_3_20 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_3_12 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_3_13 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_3_14 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_3_18 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_3_21 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_3_2 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_3_10 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_3_20 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_3_12 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_3_13 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_3_14 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_3_18 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_3_21 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
  · rcases p0 with v0|v0|v0|v0|v0|v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_3_22 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_3_23 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_3_24 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
      · rcases p2 with v2|v2|v2
        · exact cert_3_25 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · rcases p3 with v3|v3
          · exact cert_3_26 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
          · rcases p4 with v4|v4
            · exact cert_3_27 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
            · exact cert_3_28 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_3_29 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_3_30 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_3_31 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_3_32 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
      · rcases p2 with v2|v2|v2
        · exact cert_3_33 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_3_34 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_3_35 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_3_36 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_3_37 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_3_38 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_3_39 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_3_17 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_3_33 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_3_34 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_3_35 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_3_40 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_3_19 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_3_41 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_3_42 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_3_43 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_3_33 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_3_34 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_3_35 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_3_40 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_3_44 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_3_41 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_3_45 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_3_46 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_3_33 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_3_34 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_3_35 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_3_40 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_3_44 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_3_41 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_3_45 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_3_47 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_3_33 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_3_34 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_3_35 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_3_40 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_3_44 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
  · rcases p0 with v0|v0|v0|v0|v0|v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_3_48 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_3_49 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_3_50 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
      · rcases p2 with v2|v2|v2
        · exact cert_3_51 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · rcases p3 with v3|v3
          · exact cert_3_52 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
          · rcases p4 with v4|v4
            · exact cert_3_53 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
            · exact cert_3_54 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_3_55 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_3_56 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_3_57 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_3_58 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
      · rcases p2 with v2|v2|v2
        · exact cert_3_59 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_3_60 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_3_61 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_3_62 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_3_63 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_3_38 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_3_39 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_3_17 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_3_59 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_3_60 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_3_61 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_3_64 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_3_19 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_3_56 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_3_42 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_3_43 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_3_59 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_3_60 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_3_61 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_3_64 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_3_65 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_3_56 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_3_66 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_3_46 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_3_59 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_3_60 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_3_61 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_3_64 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_3_65 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_3_56 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_3_66 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_3_67 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_3_59 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_3_60 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_3_61 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_3_64 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_3_65 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
  · rcases p0 with v0|v0|v0|v0|v0|v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_3_68 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_3_69 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_3_70 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
      · rcases p2 with v2|v2|v2
        · exact cert_3_71 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · rcases p3 with v3|v3
          · exact cert_3_72 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
          · rcases p4 with v4|v4
            · exact cert_3_73 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
            · exact cert_3_74 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_3_75 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_3_76 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_3_77 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_3_78 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
      · rcases p2 with v2|v2|v2
        · exact cert_3_79 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_3_80 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_3_81 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_3_82 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_3_83 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_3_38 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_3_39 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_3_17 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_3_79 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_3_80 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_3_81 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_3_84 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_3_19 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_3_76 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_3_42 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_3_43 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_3_79 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_3_80 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_3_81 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_3_84 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_3_85 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_3_76 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_3_86 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_3_46 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_3_79 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_3_80 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_3_81 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_3_84 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_3_85 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_3_76 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_3_86 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_3_87 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_3_79 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_3_80 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_3_81 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_3_84 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_3_85 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh

end ProximityPrize.SubmissionBinaryLower.CrossDirect6412
