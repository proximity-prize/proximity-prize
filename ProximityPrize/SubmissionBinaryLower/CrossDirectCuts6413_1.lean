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

private theorem cert_4_2 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P714 x) : False := by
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
  unfold P714 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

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

private theorem cert_4_10 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P714 x) : False := by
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
  unfold P714 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_4_11 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_4_12 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate30 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : P702 x) (z18 : P714 x) : False := by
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
  unfold P714 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_4_13 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate30 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : P702 x) (z18 : P714 x) : False := by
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
  unfold P714 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_4_14 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P714 x) : False := by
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
  unfold P714 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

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

private theorem cert_4_17 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : B6412DirectRaw.Predicate9 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate27 x) (z17 : P702 x) (z18 : P714 x) : False := by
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
  unfold P714 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_4_18 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P714 x) : False := by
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
  unfold P714 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_4_19 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate27 x) (z18 : P702 x) (z19 : P714 x) : False := by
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
  unfold P714 at z19
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19]

private theorem cert_4_20 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : P702 x) (z18 : P714 x) : False := by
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
  unfold P714 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_4_21 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate30 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : P702 x) (z19 : P714 x) : False := by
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
  unfold P714 at z19
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19]

private theorem cert_4_22 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_4_23 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_4_24 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_4_25 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate31 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_4_26 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate31 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_4_27 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_4_28 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_4_29 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate31 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_4_30 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_4_31 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_4_32 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_4_33 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate31 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : P702 x) (z18 : P714 x) : False := by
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
  unfold P714 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_4_34 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate1 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate22 x) (z11 : B6412DirectRaw.Predicate26 x) (z12 : B6412DirectRaw.Predicate28 x) (z13 : B6412DirectRaw.Predicate3 x) (z14 : B6412DirectRaw.Predicate31 x) (z15 : B6412DirectRaw.Predicate4 x) (z16 : B6412DirectRaw.Predicate5 x) (z17 : B6412DirectRaw.Predicate6 x) (z18 : B6412DirectRaw.Predicate8 x) (z19 : P702 x) (z20 : P714 x) : False := by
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
  unfold P714 at z20
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, z20]

private theorem cert_4_35 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate1 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate16 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate23 x) (z10 : B6412DirectRaw.Predicate25 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate3 x) (z13 : B6412DirectRaw.Predicate31 x) (z14 : B6412DirectRaw.Predicate4 x) (z15 : B6412DirectRaw.Predicate5 x) (z16 : B6412DirectRaw.Predicate6 x) (z17 : B6412DirectRaw.Predicate8 x) (z18 : P702 x) (z19 : P714 x) : False := by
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
  unfold P714 at z19
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19]

private theorem cert_4_36 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate1 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate16 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate24 x) (z10 : B6412DirectRaw.Predicate25 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate3 x) (z13 : B6412DirectRaw.Predicate31 x) (z14 : B6412DirectRaw.Predicate4 x) (z15 : B6412DirectRaw.Predicate5 x) (z16 : B6412DirectRaw.Predicate6 x) (z17 : B6412DirectRaw.Predicate8 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_4_37 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate1 x) (z2 : B6412DirectRaw.Predicate10 x) (z3 : B6412DirectRaw.Predicate11 x) (z4 : B6412DirectRaw.Predicate12 x) (z5 : B6412DirectRaw.Predicate13 x) (z6 : B6412DirectRaw.Predicate14 x) (z7 : B6412DirectRaw.Predicate15 x) (z8 : B6412DirectRaw.Predicate17 x) (z9 : B6412DirectRaw.Predicate18 x) (z10 : B6412DirectRaw.Predicate2 x) (z11 : B6412DirectRaw.Predicate27 x) (z12 : B6412DirectRaw.Predicate28 x) (z13 : B6412DirectRaw.Predicate3 x) (z14 : B6412DirectRaw.Predicate31 x) (z15 : B6412DirectRaw.Predicate4 x) (z16 : B6412DirectRaw.Predicate5 x) (z17 : B6412DirectRaw.Predicate6 x) (z18 : B6412DirectRaw.Predicate8 x) (z19 : B6412DirectRaw.Predicate9 x) (z20 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_4_38 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : BetaKernel.Table.alphaNonzeroCross6412.Predicate27 x) (z16 : P702 x) (z17 : P714 x) : False := by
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
  unfold P714 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_4_39 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : BetaKernel.Table.alphaNonzeroCross6412.Predicate27 x) (z16 : P702 x) (z17 : P714 x) : False := by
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
  unfold P714 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_4_40 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P714 x) : False := by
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
  unfold P714 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_4_41 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P714 x) : False := by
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
  unfold P714 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_4_42 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : BetaKernel.Table.alphaNonzeroCross6412.Predicate28 x) (z16 : P702 x) (z17 : P714 x) : False := by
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
  unfold P714 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_4_43 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : B6412DirectRaw.Predicate9 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate28 x) (z17 : P702 x) (z18 : P714 x) : False := by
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
  unfold P714 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_4_44 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate31 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : P702 x) (z19 : P714 x) : False := by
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
  unfold P714 at z19
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19]

private theorem cert_4_45 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P714 x) : False := by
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
  unfold P714 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_4_46 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : B6412DirectRaw.Predicate9 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate29 x) (z17 : P702 x) (z18 : P714 x) : False := by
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
  unfold P714 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_4_47 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : P702 x) (z18 : P714 x) : False := by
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
  unfold P714 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_4_48 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_4_49 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_4_50 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_4_51 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate32 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_4_52 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate32 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_4_53 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_4_54 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_4_55 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate32 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_4_56 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P714 x) : False := by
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
  unfold P714 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_4_57 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_4_58 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_4_59 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate32 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : P702 x) (z18 : P714 x) : False := by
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
  unfold P714 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_4_60 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate32 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : P702 x) (z18 : P714 x) : False := by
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
  unfold P714 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_4_61 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P714 x) : False := by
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
  unfold P714 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_4_62 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_4_63 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate32 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_4_64 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P714 x) : False := by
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
  unfold P714 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_4_65 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate32 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : P702 x) (z19 : P714 x) : False := by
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
  unfold P714 at z19
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19]

private theorem cert_4_66 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P714 x) : False := by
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
  unfold P714 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_4_67 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : P702 x) (z18 : P714 x) : False := by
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
  unfold P714 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_4_68 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_4_69 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_4_70 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_4_71 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate33 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_4_72 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate33 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_4_73 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_4_74 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_4_75 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate33 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_4_76 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P714 x) : False := by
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
  unfold P714 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_4_77 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_4_78 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_4_79 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate33 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : P702 x) (z18 : P714 x) : False := by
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
  unfold P714 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_4_80 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate33 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : P702 x) (z18 : P714 x) : False := by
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
  unfold P714 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_4_81 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P714 x) : False := by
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
  unfold P714 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_4_82 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_4_83 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate33 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_4_84 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P714 x) : False := by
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
  unfold P714 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_4_85 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate33 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : P702 x) (z19 : P714 x) : False := by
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
  unfold P714 at z19
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19]

private theorem cert_4_86 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P714 x) : False := by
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
  unfold P714 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_4_87 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : P702 x) (z18 : P714 x) : False := by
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
        · exact cert_4_2 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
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
        · exact cert_4_2 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_4_10 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_4_11 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
      · rcases p2 with v2|v2|v2
        · exact cert_4_12 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_4_13 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_4_14 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_4_15 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_4_16 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_4_2 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_4_10 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_4_17 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_4_12 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_4_13 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_4_14 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_4_18 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_4_19 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_4_2 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_4_10 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_4_20 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_4_12 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_4_13 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_4_14 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_4_18 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_4_21 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_4_2 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_4_10 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_4_20 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_4_12 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_4_13 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_4_14 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_4_18 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_4_21 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_4_2 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_4_10 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_4_20 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_4_12 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_4_13 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_4_14 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_4_18 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_4_21 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
  · rcases p0 with v0|v0|v0|v0|v0|v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_4_22 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_4_23 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_4_24 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
      · rcases p2 with v2|v2|v2
        · exact cert_4_25 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · rcases p3 with v3|v3
          · exact cert_4_26 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
          · rcases p4 with v4|v4
            · exact cert_4_27 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
            · exact cert_4_28 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_4_29 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_4_30 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_4_31 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_4_32 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
      · rcases p2 with v2|v2|v2
        · exact cert_4_33 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_4_34 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_4_35 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_4_36 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_4_37 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_4_38 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_4_39 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_4_17 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_4_33 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_4_34 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_4_35 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_4_40 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_4_19 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_4_41 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_4_42 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_4_43 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_4_33 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_4_34 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_4_35 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_4_40 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_4_44 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_4_41 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_4_45 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_4_46 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_4_33 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_4_34 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_4_35 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_4_40 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_4_44 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_4_41 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_4_45 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_4_47 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_4_33 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_4_34 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_4_35 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_4_40 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_4_44 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
  · rcases p0 with v0|v0|v0|v0|v0|v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_4_48 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_4_49 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_4_50 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
      · rcases p2 with v2|v2|v2
        · exact cert_4_51 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · rcases p3 with v3|v3
          · exact cert_4_52 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
          · rcases p4 with v4|v4
            · exact cert_4_53 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
            · exact cert_4_54 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_4_55 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_4_56 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_4_57 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_4_58 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
      · rcases p2 with v2|v2|v2
        · exact cert_4_59 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_4_60 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_4_61 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_4_62 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_4_63 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_4_38 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_4_39 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_4_17 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_4_59 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_4_60 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_4_61 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_4_64 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_4_19 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_4_56 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_4_42 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_4_43 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_4_59 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_4_60 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_4_61 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_4_64 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_4_65 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_4_56 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_4_66 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_4_46 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_4_59 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_4_60 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_4_61 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_4_64 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_4_65 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_4_56 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_4_66 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_4_67 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_4_59 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_4_60 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_4_61 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_4_64 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_4_65 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
  · rcases p0 with v0|v0|v0|v0|v0|v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_4_68 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_4_69 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_4_70 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
      · rcases p2 with v2|v2|v2
        · exact cert_4_71 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · rcases p3 with v3|v3
          · exact cert_4_72 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
          · rcases p4 with v4|v4
            · exact cert_4_73 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
            · exact cert_4_74 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_4_75 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_4_76 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_4_77 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_4_78 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
      · rcases p2 with v2|v2|v2
        · exact cert_4_79 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_4_80 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_4_81 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_4_82 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_4_83 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_4_38 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_4_39 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_4_17 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_4_79 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_4_80 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_4_81 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_4_84 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_4_19 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_4_76 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_4_42 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_4_43 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_4_79 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_4_80 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_4_81 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_4_84 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_4_85 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_4_76 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_4_86 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_4_46 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_4_79 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_4_80 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_4_81 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_4_84 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_4_85 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_4_76 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_4_86 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_4_87 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_4_79 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_4_80 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_4_81 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_4_84 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_4_85 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh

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

private theorem cert_5_2 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P715 x) : False := by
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
  unfold P715 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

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

private theorem cert_5_10 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P715 x) : False := by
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
  unfold P715 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_5_11 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_5_12 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate30 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : P702 x) (z18 : P715 x) : False := by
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
  unfold P715 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_5_13 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate30 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : P702 x) (z18 : P715 x) : False := by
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
  unfold P715 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_5_14 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P715 x) : False := by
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
  unfold P715 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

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

private theorem cert_5_17 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : B6412DirectRaw.Predicate9 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate27 x) (z17 : P702 x) (z18 : P715 x) : False := by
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
  unfold P715 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_5_18 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P715 x) : False := by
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
  unfold P715 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_5_19 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate27 x) (z18 : P702 x) (z19 : P715 x) : False := by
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
  unfold P715 at z19
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19]

private theorem cert_5_20 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : P702 x) (z18 : P715 x) : False := by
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
  unfold P715 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_5_21 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate30 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : P702 x) (z19 : P715 x) : False := by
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
  unfold P715 at z19
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19]

private theorem cert_5_22 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_5_23 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_5_24 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_5_25 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate31 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_5_26 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate31 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_5_27 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_5_28 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_5_29 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate31 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_5_30 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_5_31 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_5_32 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_5_33 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate31 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : P702 x) (z18 : P715 x) : False := by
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
  unfold P715 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_5_34 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate1 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate22 x) (z11 : B6412DirectRaw.Predicate26 x) (z12 : B6412DirectRaw.Predicate28 x) (z13 : B6412DirectRaw.Predicate3 x) (z14 : B6412DirectRaw.Predicate31 x) (z15 : B6412DirectRaw.Predicate4 x) (z16 : B6412DirectRaw.Predicate5 x) (z17 : B6412DirectRaw.Predicate6 x) (z18 : B6412DirectRaw.Predicate8 x) (z19 : P702 x) (z20 : P715 x) : False := by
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
  unfold P715 at z20
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, z20]

private theorem cert_5_35 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate1 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate16 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate23 x) (z10 : B6412DirectRaw.Predicate25 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate3 x) (z13 : B6412DirectRaw.Predicate31 x) (z14 : B6412DirectRaw.Predicate4 x) (z15 : B6412DirectRaw.Predicate5 x) (z16 : B6412DirectRaw.Predicate6 x) (z17 : B6412DirectRaw.Predicate8 x) (z18 : P702 x) (z19 : P715 x) : False := by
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
  unfold P715 at z19
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19]

private theorem cert_5_36 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate1 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate16 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate24 x) (z10 : B6412DirectRaw.Predicate25 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate3 x) (z13 : B6412DirectRaw.Predicate31 x) (z14 : B6412DirectRaw.Predicate4 x) (z15 : B6412DirectRaw.Predicate5 x) (z16 : B6412DirectRaw.Predicate6 x) (z17 : B6412DirectRaw.Predicate8 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_5_37 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate1 x) (z2 : B6412DirectRaw.Predicate10 x) (z3 : B6412DirectRaw.Predicate11 x) (z4 : B6412DirectRaw.Predicate12 x) (z5 : B6412DirectRaw.Predicate13 x) (z6 : B6412DirectRaw.Predicate14 x) (z7 : B6412DirectRaw.Predicate15 x) (z8 : B6412DirectRaw.Predicate17 x) (z9 : B6412DirectRaw.Predicate18 x) (z10 : B6412DirectRaw.Predicate2 x) (z11 : B6412DirectRaw.Predicate27 x) (z12 : B6412DirectRaw.Predicate28 x) (z13 : B6412DirectRaw.Predicate3 x) (z14 : B6412DirectRaw.Predicate31 x) (z15 : B6412DirectRaw.Predicate4 x) (z16 : B6412DirectRaw.Predicate5 x) (z17 : B6412DirectRaw.Predicate6 x) (z18 : B6412DirectRaw.Predicate8 x) (z19 : B6412DirectRaw.Predicate9 x) (z20 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_5_38 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : BetaKernel.Table.alphaNonzeroCross6412.Predicate27 x) (z16 : P702 x) (z17 : P715 x) : False := by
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
  unfold P715 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_5_39 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : BetaKernel.Table.alphaNonzeroCross6412.Predicate27 x) (z16 : P702 x) (z17 : P715 x) : False := by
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
  unfold P715 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_5_40 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P715 x) : False := by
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
  unfold P715 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_5_41 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P715 x) : False := by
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
  unfold P715 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_5_42 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : BetaKernel.Table.alphaNonzeroCross6412.Predicate28 x) (z16 : P702 x) (z17 : P715 x) : False := by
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
  unfold P715 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_5_43 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : B6412DirectRaw.Predicate9 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate28 x) (z17 : P702 x) (z18 : P715 x) : False := by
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
  unfold P715 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_5_44 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate31 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : P702 x) (z19 : P715 x) : False := by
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
  unfold P715 at z19
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19]

private theorem cert_5_45 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P715 x) : False := by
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
  unfold P715 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_5_46 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : B6412DirectRaw.Predicate9 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate29 x) (z17 : P702 x) (z18 : P715 x) : False := by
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
  unfold P715 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_5_47 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : P702 x) (z18 : P715 x) : False := by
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
  unfold P715 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_5_48 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_5_49 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_5_50 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_5_51 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate32 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_5_52 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate32 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_5_53 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_5_54 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_5_55 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate32 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_5_56 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P715 x) : False := by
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
  unfold P715 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_5_57 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_5_58 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_5_59 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate32 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : P702 x) (z18 : P715 x) : False := by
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
  unfold P715 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_5_60 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate32 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : P702 x) (z18 : P715 x) : False := by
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
  unfold P715 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_5_61 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P715 x) : False := by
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
  unfold P715 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_5_62 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_5_63 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate32 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_5_64 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P715 x) : False := by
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
  unfold P715 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_5_65 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate32 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : P702 x) (z19 : P715 x) : False := by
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
  unfold P715 at z19
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19]

private theorem cert_5_66 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P715 x) : False := by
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
  unfold P715 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_5_67 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : P702 x) (z18 : P715 x) : False := by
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
  unfold P715 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_5_68 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_5_69 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_5_70 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_5_71 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate33 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_5_72 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate33 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_5_73 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_5_74 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_5_75 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate33 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_5_76 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P715 x) : False := by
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
  unfold P715 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_5_77 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_5_78 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_5_79 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate33 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : P702 x) (z18 : P715 x) : False := by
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
  unfold P715 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_5_80 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate33 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : P702 x) (z18 : P715 x) : False := by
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
  unfold P715 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_5_81 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P715 x) : False := by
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
  unfold P715 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_5_82 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_5_83 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate33 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_5_84 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P715 x) : False := by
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
  unfold P715 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_5_85 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate33 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : P702 x) (z19 : P715 x) : False := by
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
  unfold P715 at z19
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19]

private theorem cert_5_86 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P715 x) : False := by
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
  unfold P715 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_5_87 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : P702 x) (z18 : P715 x) : False := by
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
        · exact cert_5_2 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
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
        · exact cert_5_2 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_5_10 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_5_11 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
      · rcases p2 with v2|v2|v2
        · exact cert_5_12 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_5_13 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_5_14 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_5_15 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_5_16 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_5_2 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_5_10 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_5_17 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_5_12 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_5_13 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_5_14 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_5_18 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_5_19 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_5_2 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_5_10 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_5_20 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_5_12 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_5_13 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_5_14 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_5_18 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_5_21 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_5_2 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_5_10 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_5_20 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_5_12 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_5_13 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_5_14 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_5_18 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_5_21 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_5_2 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_5_10 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_5_20 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_5_12 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_5_13 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_5_14 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_5_18 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_5_21 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
  · rcases p0 with v0|v0|v0|v0|v0|v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_5_22 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_5_23 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_5_24 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
      · rcases p2 with v2|v2|v2
        · exact cert_5_25 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · rcases p3 with v3|v3
          · exact cert_5_26 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
          · rcases p4 with v4|v4
            · exact cert_5_27 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
            · exact cert_5_28 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_5_29 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_5_30 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_5_31 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_5_32 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
      · rcases p2 with v2|v2|v2
        · exact cert_5_33 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_5_34 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_5_35 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_5_36 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_5_37 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_5_38 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_5_39 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_5_17 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_5_33 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_5_34 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_5_35 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_5_40 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_5_19 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_5_41 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_5_42 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_5_43 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_5_33 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_5_34 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_5_35 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_5_40 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_5_44 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_5_41 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_5_45 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_5_46 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_5_33 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_5_34 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_5_35 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_5_40 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_5_44 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_5_41 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_5_45 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_5_47 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_5_33 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_5_34 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_5_35 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_5_40 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_5_44 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
  · rcases p0 with v0|v0|v0|v0|v0|v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_5_48 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_5_49 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_5_50 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
      · rcases p2 with v2|v2|v2
        · exact cert_5_51 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · rcases p3 with v3|v3
          · exact cert_5_52 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
          · rcases p4 with v4|v4
            · exact cert_5_53 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
            · exact cert_5_54 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_5_55 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_5_56 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_5_57 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_5_58 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
      · rcases p2 with v2|v2|v2
        · exact cert_5_59 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_5_60 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_5_61 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_5_62 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_5_63 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_5_38 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_5_39 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_5_17 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_5_59 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_5_60 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_5_61 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_5_64 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_5_19 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_5_56 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_5_42 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_5_43 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_5_59 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_5_60 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_5_61 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_5_64 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_5_65 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_5_56 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_5_66 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_5_46 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_5_59 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_5_60 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_5_61 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_5_64 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_5_65 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_5_56 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_5_66 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_5_67 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_5_59 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_5_60 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_5_61 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_5_64 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_5_65 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
  · rcases p0 with v0|v0|v0|v0|v0|v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_5_68 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_5_69 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_5_70 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
      · rcases p2 with v2|v2|v2
        · exact cert_5_71 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · rcases p3 with v3|v3
          · exact cert_5_72 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
          · rcases p4 with v4|v4
            · exact cert_5_73 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
            · exact cert_5_74 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_5_75 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_5_76 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_5_77 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_5_78 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
      · rcases p2 with v2|v2|v2
        · exact cert_5_79 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_5_80 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_5_81 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_5_82 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_5_83 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_5_38 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_5_39 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_5_17 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_5_79 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_5_80 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_5_81 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_5_84 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_5_19 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_5_76 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_5_42 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_5_43 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_5_79 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_5_80 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_5_81 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_5_84 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_5_85 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_5_76 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_5_86 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_5_46 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_5_79 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_5_80 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_5_81 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_5_84 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_5_85 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_5_76 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_5_86 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_5_87 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_5_79 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_5_80 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_5_81 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_5_84 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_5_85 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh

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

private theorem cert_6_2 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P716 x) : False := by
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
  unfold P716 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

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

private theorem cert_6_10 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P716 x) : False := by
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
  unfold P716 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_6_11 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_6_12 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate30 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : P702 x) (z18 : P716 x) : False := by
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
  unfold P716 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_6_13 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate30 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : P702 x) (z18 : P716 x) : False := by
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
  unfold P716 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_6_14 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P716 x) : False := by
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
  unfold P716 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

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

private theorem cert_6_17 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : B6412DirectRaw.Predicate9 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate27 x) (z17 : P702 x) (z18 : P716 x) : False := by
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
  unfold P716 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_6_18 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P716 x) : False := by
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
  unfold P716 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_6_19 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate27 x) (z18 : P702 x) (z19 : P716 x) : False := by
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
  unfold P716 at z19
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19]

private theorem cert_6_20 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : P702 x) (z18 : P716 x) : False := by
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
  unfold P716 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_6_21 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate30 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : P702 x) (z19 : P716 x) : False := by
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
  unfold P716 at z19
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19]

private theorem cert_6_22 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_6_23 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_6_24 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_6_25 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate31 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_6_26 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate31 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_6_27 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_6_28 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_6_29 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate31 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_6_30 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_6_31 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_6_32 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_6_33 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate31 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : P702 x) (z18 : P716 x) : False := by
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
  unfold P716 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_6_34 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate1 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate22 x) (z11 : B6412DirectRaw.Predicate26 x) (z12 : B6412DirectRaw.Predicate28 x) (z13 : B6412DirectRaw.Predicate3 x) (z14 : B6412DirectRaw.Predicate31 x) (z15 : B6412DirectRaw.Predicate4 x) (z16 : B6412DirectRaw.Predicate5 x) (z17 : B6412DirectRaw.Predicate6 x) (z18 : B6412DirectRaw.Predicate8 x) (z19 : P702 x) (z20 : P716 x) : False := by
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
  unfold P716 at z20
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, z20]

private theorem cert_6_35 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate1 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate16 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate23 x) (z10 : B6412DirectRaw.Predicate25 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate3 x) (z13 : B6412DirectRaw.Predicate31 x) (z14 : B6412DirectRaw.Predicate4 x) (z15 : B6412DirectRaw.Predicate5 x) (z16 : B6412DirectRaw.Predicate6 x) (z17 : B6412DirectRaw.Predicate8 x) (z18 : P702 x) (z19 : P716 x) : False := by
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
  unfold P716 at z19
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19]

private theorem cert_6_36 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate1 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate16 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate24 x) (z10 : B6412DirectRaw.Predicate25 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate3 x) (z13 : B6412DirectRaw.Predicate31 x) (z14 : B6412DirectRaw.Predicate4 x) (z15 : B6412DirectRaw.Predicate5 x) (z16 : B6412DirectRaw.Predicate6 x) (z17 : B6412DirectRaw.Predicate8 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_6_37 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate1 x) (z2 : B6412DirectRaw.Predicate10 x) (z3 : B6412DirectRaw.Predicate11 x) (z4 : B6412DirectRaw.Predicate12 x) (z5 : B6412DirectRaw.Predicate13 x) (z6 : B6412DirectRaw.Predicate14 x) (z7 : B6412DirectRaw.Predicate15 x) (z8 : B6412DirectRaw.Predicate17 x) (z9 : B6412DirectRaw.Predicate18 x) (z10 : B6412DirectRaw.Predicate2 x) (z11 : B6412DirectRaw.Predicate27 x) (z12 : B6412DirectRaw.Predicate28 x) (z13 : B6412DirectRaw.Predicate3 x) (z14 : B6412DirectRaw.Predicate31 x) (z15 : B6412DirectRaw.Predicate4 x) (z16 : B6412DirectRaw.Predicate5 x) (z17 : B6412DirectRaw.Predicate6 x) (z18 : B6412DirectRaw.Predicate8 x) (z19 : B6412DirectRaw.Predicate9 x) (z20 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_6_38 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : BetaKernel.Table.alphaNonzeroCross6412.Predicate27 x) (z16 : P702 x) (z17 : P716 x) : False := by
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
  unfold P716 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_6_39 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : BetaKernel.Table.alphaNonzeroCross6412.Predicate27 x) (z16 : P702 x) (z17 : P716 x) : False := by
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
  unfold P716 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_6_40 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P716 x) : False := by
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
  unfold P716 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_6_41 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P716 x) : False := by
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
  unfold P716 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_6_42 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : BetaKernel.Table.alphaNonzeroCross6412.Predicate28 x) (z16 : P702 x) (z17 : P716 x) : False := by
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
  unfold P716 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_6_43 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : B6412DirectRaw.Predicate9 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate28 x) (z17 : P702 x) (z18 : P716 x) : False := by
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
  unfold P716 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_6_44 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate31 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : P702 x) (z19 : P716 x) : False := by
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
  unfold P716 at z19
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19]

private theorem cert_6_45 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P716 x) : False := by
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
  unfold P716 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_6_46 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : B6412DirectRaw.Predicate9 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate29 x) (z17 : P702 x) (z18 : P716 x) : False := by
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
  unfold P716 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_6_47 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : P702 x) (z18 : P716 x) : False := by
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
  unfold P716 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_6_48 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_6_49 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_6_50 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_6_51 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate32 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_6_52 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate32 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_6_53 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_6_54 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_6_55 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate32 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_6_56 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P716 x) : False := by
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
  unfold P716 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_6_57 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_6_58 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_6_59 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate32 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : P702 x) (z18 : P716 x) : False := by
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
  unfold P716 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_6_60 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate32 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : P702 x) (z18 : P716 x) : False := by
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
  unfold P716 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_6_61 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P716 x) : False := by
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
  unfold P716 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_6_62 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_6_63 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate32 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_6_64 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P716 x) : False := by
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
  unfold P716 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_6_65 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate32 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : P702 x) (z19 : P716 x) : False := by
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
  unfold P716 at z19
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19]

private theorem cert_6_66 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P716 x) : False := by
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
  unfold P716 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_6_67 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : P702 x) (z18 : P716 x) : False := by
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
  unfold P716 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_6_68 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_6_69 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_6_70 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_6_71 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate33 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_6_72 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate33 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_6_73 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_6_74 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_6_75 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate33 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_6_76 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P716 x) : False := by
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
  unfold P716 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_6_77 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_6_78 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_6_79 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate33 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : P702 x) (z18 : P716 x) : False := by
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
  unfold P716 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_6_80 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate33 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : P702 x) (z18 : P716 x) : False := by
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
  unfold P716 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_6_81 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P716 x) : False := by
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
  unfold P716 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_6_82 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_6_83 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate33 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_6_84 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P716 x) : False := by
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
  unfold P716 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_6_85 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate33 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : P702 x) (z19 : P716 x) : False := by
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
  unfold P716 at z19
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19]

private theorem cert_6_86 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P716 x) : False := by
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
  unfold P716 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_6_87 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : P702 x) (z18 : P716 x) : False := by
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
        · exact cert_6_2 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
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
        · exact cert_6_2 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_6_10 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_6_11 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
      · rcases p2 with v2|v2|v2
        · exact cert_6_12 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_6_13 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_6_14 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_6_15 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_6_16 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_6_2 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_6_10 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_6_17 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_6_12 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_6_13 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_6_14 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_6_18 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_6_19 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_6_2 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_6_10 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_6_20 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_6_12 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_6_13 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_6_14 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_6_18 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_6_21 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_6_2 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_6_10 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_6_20 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_6_12 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_6_13 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_6_14 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_6_18 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_6_21 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_6_2 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_6_10 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_6_20 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_6_12 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_6_13 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_6_14 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_6_18 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_6_21 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
  · rcases p0 with v0|v0|v0|v0|v0|v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_6_22 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_6_23 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_6_24 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
      · rcases p2 with v2|v2|v2
        · exact cert_6_25 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · rcases p3 with v3|v3
          · exact cert_6_26 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
          · rcases p4 with v4|v4
            · exact cert_6_27 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
            · exact cert_6_28 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_6_29 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_6_30 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_6_31 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_6_32 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
      · rcases p2 with v2|v2|v2
        · exact cert_6_33 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_6_34 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_6_35 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_6_36 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_6_37 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_6_38 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_6_39 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_6_17 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_6_33 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_6_34 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_6_35 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_6_40 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_6_19 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_6_41 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_6_42 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_6_43 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_6_33 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_6_34 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_6_35 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_6_40 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_6_44 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_6_41 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_6_45 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_6_46 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_6_33 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_6_34 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_6_35 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_6_40 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_6_44 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_6_41 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_6_45 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_6_47 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_6_33 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_6_34 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_6_35 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_6_40 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_6_44 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
  · rcases p0 with v0|v0|v0|v0|v0|v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_6_48 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_6_49 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_6_50 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
      · rcases p2 with v2|v2|v2
        · exact cert_6_51 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · rcases p3 with v3|v3
          · exact cert_6_52 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
          · rcases p4 with v4|v4
            · exact cert_6_53 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
            · exact cert_6_54 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_6_55 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_6_56 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_6_57 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_6_58 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
      · rcases p2 with v2|v2|v2
        · exact cert_6_59 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_6_60 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_6_61 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_6_62 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_6_63 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_6_38 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_6_39 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_6_17 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_6_59 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_6_60 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_6_61 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_6_64 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_6_19 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_6_56 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_6_42 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_6_43 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_6_59 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_6_60 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_6_61 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_6_64 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_6_65 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_6_56 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_6_66 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_6_46 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_6_59 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_6_60 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_6_61 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_6_64 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_6_65 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_6_56 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_6_66 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_6_67 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_6_59 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_6_60 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_6_61 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_6_64 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_6_65 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
  · rcases p0 with v0|v0|v0|v0|v0|v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_6_68 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_6_69 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_6_70 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
      · rcases p2 with v2|v2|v2
        · exact cert_6_71 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · rcases p3 with v3|v3
          · exact cert_6_72 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
          · rcases p4 with v4|v4
            · exact cert_6_73 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
            · exact cert_6_74 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_6_75 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_6_76 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_6_77 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_6_78 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
      · rcases p2 with v2|v2|v2
        · exact cert_6_79 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_6_80 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_6_81 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_6_82 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_6_83 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_6_38 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_6_39 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_6_17 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_6_79 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_6_80 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_6_81 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_6_84 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_6_19 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_6_76 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_6_42 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_6_43 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_6_79 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_6_80 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_6_81 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_6_84 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_6_85 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_6_76 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_6_86 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_6_46 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_6_79 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_6_80 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_6_81 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_6_84 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_6_85 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_6_76 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_6_86 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_6_87 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_6_79 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_6_80 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_6_81 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_6_84 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_6_85 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh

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

private theorem cert_7_2 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P717 x) : False := by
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
  unfold P717 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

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

private theorem cert_7_10 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P717 x) : False := by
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
  unfold P717 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_7_11 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_7_12 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate30 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : P702 x) (z18 : P717 x) : False := by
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
  unfold P717 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_7_13 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate30 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : P702 x) (z18 : P717 x) : False := by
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
  unfold P717 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_7_14 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P717 x) : False := by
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
  unfold P717 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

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

private theorem cert_7_17 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : B6412DirectRaw.Predicate9 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate27 x) (z17 : P702 x) (z18 : P717 x) : False := by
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
  unfold P717 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_7_18 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P717 x) : False := by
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
  unfold P717 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_7_19 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate27 x) (z18 : P702 x) (z19 : P717 x) : False := by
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
  unfold P717 at z19
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19]

private theorem cert_7_20 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate30 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : P702 x) (z18 : P717 x) : False := by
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
  unfold P717 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_7_21 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate30 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : P702 x) (z19 : P717 x) : False := by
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
  unfold P717 at z19
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19]

private theorem cert_7_22 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_7_23 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_7_24 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_7_25 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate31 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_7_26 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate31 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_7_27 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_7_28 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_7_29 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate31 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_7_30 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_7_31 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_7_32 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_7_33 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate31 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : P702 x) (z18 : P717 x) : False := by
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
  unfold P717 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_7_34 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate1 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate22 x) (z11 : B6412DirectRaw.Predicate26 x) (z12 : B6412DirectRaw.Predicate28 x) (z13 : B6412DirectRaw.Predicate3 x) (z14 : B6412DirectRaw.Predicate31 x) (z15 : B6412DirectRaw.Predicate4 x) (z16 : B6412DirectRaw.Predicate5 x) (z17 : B6412DirectRaw.Predicate6 x) (z18 : B6412DirectRaw.Predicate8 x) (z19 : P702 x) (z20 : P717 x) : False := by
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
  unfold P717 at z20
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, z20]

private theorem cert_7_35 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate1 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate16 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate23 x) (z10 : B6412DirectRaw.Predicate25 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate3 x) (z13 : B6412DirectRaw.Predicate31 x) (z14 : B6412DirectRaw.Predicate4 x) (z15 : B6412DirectRaw.Predicate5 x) (z16 : B6412DirectRaw.Predicate6 x) (z17 : B6412DirectRaw.Predicate8 x) (z18 : P702 x) (z19 : P717 x) : False := by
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
  unfold P717 at z19
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19]

private theorem cert_7_36 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate1 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate16 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate24 x) (z10 : B6412DirectRaw.Predicate25 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate3 x) (z13 : B6412DirectRaw.Predicate31 x) (z14 : B6412DirectRaw.Predicate4 x) (z15 : B6412DirectRaw.Predicate5 x) (z16 : B6412DirectRaw.Predicate6 x) (z17 : B6412DirectRaw.Predicate8 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_7_37 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate1 x) (z2 : B6412DirectRaw.Predicate10 x) (z3 : B6412DirectRaw.Predicate11 x) (z4 : B6412DirectRaw.Predicate12 x) (z5 : B6412DirectRaw.Predicate13 x) (z6 : B6412DirectRaw.Predicate14 x) (z7 : B6412DirectRaw.Predicate15 x) (z8 : B6412DirectRaw.Predicate17 x) (z9 : B6412DirectRaw.Predicate18 x) (z10 : B6412DirectRaw.Predicate2 x) (z11 : B6412DirectRaw.Predicate27 x) (z12 : B6412DirectRaw.Predicate28 x) (z13 : B6412DirectRaw.Predicate3 x) (z14 : B6412DirectRaw.Predicate31 x) (z15 : B6412DirectRaw.Predicate4 x) (z16 : B6412DirectRaw.Predicate5 x) (z17 : B6412DirectRaw.Predicate6 x) (z18 : B6412DirectRaw.Predicate8 x) (z19 : B6412DirectRaw.Predicate9 x) (z20 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_7_38 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : BetaKernel.Table.alphaNonzeroCross6412.Predicate27 x) (z16 : P702 x) (z17 : P717 x) : False := by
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
  unfold P717 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_7_39 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : BetaKernel.Table.alphaNonzeroCross6412.Predicate27 x) (z16 : P702 x) (z17 : P717 x) : False := by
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
  unfold P717 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_7_40 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P717 x) : False := by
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
  unfold P717 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_7_41 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P717 x) : False := by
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
  unfold P717 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_7_42 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : BetaKernel.Table.alphaNonzeroCross6412.Predicate28 x) (z16 : P702 x) (z17 : P717 x) : False := by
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
  unfold P717 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_7_43 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : B6412DirectRaw.Predicate9 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate28 x) (z17 : P702 x) (z18 : P717 x) : False := by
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
  unfold P717 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_7_44 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate31 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : P702 x) (z19 : P717 x) : False := by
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
  unfold P717 at z19
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19]

private theorem cert_7_45 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P717 x) : False := by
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
  unfold P717 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_7_46 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate4 x) (z12 : B6412DirectRaw.Predicate5 x) (z13 : B6412DirectRaw.Predicate6 x) (z14 : B6412DirectRaw.Predicate8 x) (z15 : B6412DirectRaw.Predicate9 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate29 x) (z17 : P702 x) (z18 : P717 x) : False := by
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
  unfold P717 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_7_47 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate31 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : P702 x) (z18 : P717 x) : False := by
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
  unfold P717 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_7_48 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_7_49 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_7_50 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_7_51 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate32 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_7_52 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate32 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_7_53 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_7_54 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_7_55 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate32 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_7_56 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P717 x) : False := by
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
  unfold P717 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_7_57 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_7_58 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_7_59 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate32 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : P702 x) (z18 : P717 x) : False := by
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
  unfold P717 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_7_60 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate32 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : P702 x) (z18 : P717 x) : False := by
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
  unfold P717 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_7_61 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P717 x) : False := by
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
  unfold P717 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_7_62 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_7_63 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate32 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_7_64 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P717 x) : False := by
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
  unfold P717 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_7_65 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate32 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : P702 x) (z19 : P717 x) : False := by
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
  unfold P717 at z19
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19]

private theorem cert_7_66 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P717 x) : False := by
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
  unfold P717 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_7_67 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate32 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : P702 x) (z18 : P717 x) : False := by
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
  unfold P717 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_7_68 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_7_69 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_7_70 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_7_71 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate33 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_7_72 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate33 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_7_73 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_7_74 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_7_75 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate33 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate18 x) : False := by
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

private theorem cert_7_76 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P717 x) : False := by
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
  unfold P717 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_7_77 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_7_78 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_7_79 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate21 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate33 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : P702 x) (z18 : P717 x) : False := by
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
  unfold P717 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_7_80 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate22 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate33 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : P702 x) (z18 : P717 x) : False := by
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
  unfold P717 at z18
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18]

private theorem cert_7_81 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate23 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P717 x) : False := by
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
  unfold P717 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_7_82 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_7_83 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate33 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : BetaKernel.Table.alphaNonzeroCross6412.Predicate26 x) : False := by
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

private theorem cert_7_84 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate11 x) (z2 : B6412DirectRaw.Predicate12 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate16 x) (z5 : B6412DirectRaw.Predicate17 x) (z6 : B6412DirectRaw.Predicate18 x) (z7 : B6412DirectRaw.Predicate2 x) (z8 : B6412DirectRaw.Predicate24 x) (z9 : B6412DirectRaw.Predicate25 x) (z10 : B6412DirectRaw.Predicate28 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P717 x) : False := by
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
  unfold P717 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_7_85 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate12 x) (z4 : B6412DirectRaw.Predicate13 x) (z5 : B6412DirectRaw.Predicate14 x) (z6 : B6412DirectRaw.Predicate15 x) (z7 : B6412DirectRaw.Predicate17 x) (z8 : B6412DirectRaw.Predicate18 x) (z9 : B6412DirectRaw.Predicate2 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate28 x) (z12 : B6412DirectRaw.Predicate33 x) (z13 : B6412DirectRaw.Predicate4 x) (z14 : B6412DirectRaw.Predicate5 x) (z15 : B6412DirectRaw.Predicate6 x) (z16 : B6412DirectRaw.Predicate8 x) (z17 : B6412DirectRaw.Predicate9 x) (z18 : P702 x) (z19 : P717 x) : False := by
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
  unfold P717 at z19
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19]

private theorem cert_7_86 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate26 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : P702 x) (z17 : P717 x) : False := by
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
  unfold P717 at z17
  linarith only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17]

private theorem cert_7_87 (x : ℕ→ℚ) (z0 : B6412DirectRaw.Predicate0 x) (z1 : B6412DirectRaw.Predicate10 x) (z2 : B6412DirectRaw.Predicate11 x) (z3 : B6412DirectRaw.Predicate13 x) (z4 : B6412DirectRaw.Predicate14 x) (z5 : B6412DirectRaw.Predicate15 x) (z6 : B6412DirectRaw.Predicate17 x) (z7 : B6412DirectRaw.Predicate18 x) (z8 : B6412DirectRaw.Predicate2 x) (z9 : B6412DirectRaw.Predicate20 x) (z10 : B6412DirectRaw.Predicate27 x) (z11 : B6412DirectRaw.Predicate33 x) (z12 : B6412DirectRaw.Predicate4 x) (z13 : B6412DirectRaw.Predicate5 x) (z14 : B6412DirectRaw.Predicate6 x) (z15 : B6412DirectRaw.Predicate8 x) (z16 : B6412DirectRaw.Predicate9 x) (z17 : P702 x) (z18 : P717 x) : False := by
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
        · exact cert_7_2 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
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
        · exact cert_7_2 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_7_10 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_7_11 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
      · rcases p2 with v2|v2|v2
        · exact cert_7_12 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_7_13 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_7_14 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_7_15 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_7_16 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_7_2 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_7_10 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_7_17 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_7_12 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_7_13 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_7_14 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_7_18 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_7_19 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_7_2 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_7_10 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_7_20 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_7_12 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_7_13 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_7_14 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_7_18 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_7_21 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_7_2 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_7_10 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_7_20 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_7_12 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_7_13 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_7_14 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_7_18 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_7_21 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_7_2 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_7_10 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_7_20 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_7_12 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_7_13 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_7_14 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_7_18 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_7_21 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
  · rcases p0 with v0|v0|v0|v0|v0|v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_7_22 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_7_23 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_7_24 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
      · rcases p2 with v2|v2|v2
        · exact cert_7_25 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · rcases p3 with v3|v3
          · exact cert_7_26 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
          · rcases p4 with v4|v4
            · exact cert_7_27 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
            · exact cert_7_28 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_7_29 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_7_30 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_7_31 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_7_32 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
      · rcases p2 with v2|v2|v2
        · exact cert_7_33 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_7_34 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_7_35 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_7_36 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_7_37 x src.row0 src.row1 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_7_38 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_7_39 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_7_17 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_7_33 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_7_34 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_7_35 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_7_40 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_7_19 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_7_41 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_7_42 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_7_43 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_7_33 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_7_34 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_7_35 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_7_40 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_7_44 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_7_41 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_7_45 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_7_46 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_7_33 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_7_34 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_7_35 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_7_40 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_7_44 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_7_41 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_7_45 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_7_47 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_7_33 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_7_34 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_7_35 x src.row0 src.row1 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 src.row3 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_7_40 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_7_44 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
  · rcases p0 with v0|v0|v0|v0|v0|v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_7_48 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_7_49 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_7_50 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
      · rcases p2 with v2|v2|v2
        · exact cert_7_51 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · rcases p3 with v3|v3
          · exact cert_7_52 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
          · rcases p4 with v4|v4
            · exact cert_7_53 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
            · exact cert_7_54 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_7_55 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_7_56 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_7_57 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_7_58 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
      · rcases p2 with v2|v2|v2
        · exact cert_7_59 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_7_60 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_7_61 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_7_62 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_7_63 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_7_38 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_7_39 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_7_17 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_7_59 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_7_60 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_7_61 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_7_64 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_7_19 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_7_56 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_7_42 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_7_43 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_7_59 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_7_60 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_7_61 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_7_64 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_7_65 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_7_56 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_7_66 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_7_46 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_7_59 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_7_60 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_7_61 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_7_64 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_7_65 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_7_56 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_7_66 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_7_67 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_7_59 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_7_60 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_7_61 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_7_64 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_7_65 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
  · rcases p0 with v0|v0|v0|v0|v0|v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_7_68 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_7_69 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_7_70 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
      · rcases p2 with v2|v2|v2
        · exact cert_7_71 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · rcases p3 with v3|v3
          · exact cert_7_72 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
          · rcases p4 with v4|v4
            · exact cert_7_73 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
            · exact cert_7_74 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_7_75 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_7_76 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_7_77 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_7_78 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
      · rcases p2 with v2|v2|v2
        · exact cert_7_79 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_7_80 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_7_81 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_7_82 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 v0
        · exact cert_7_83 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 v0
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_7_38 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_7_39 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_7_17 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_7_79 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_7_80 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_7_81 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_7_84 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_7_19 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_7_76 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_7_42 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 v0 a702 hsh
        · exact cert_7_43 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_7_79 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_7_80 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_7_81 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_7_84 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_7_85 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_7_76 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_7_86 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_7_46 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 src.row4 src.row5 src.row6 src.row8 src.row9 v0 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_7_79 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_7_80 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_7_81 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_7_84 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_7_85 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
    · rcases p1 with v1|v1
      · rcases p2 with v2|v2|v2
        · exact cert_7_76 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_7_86 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_7_87 x src.row0 src.row10 src.row11 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v1 v2 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh
      · rcases p2 with v2|v2|v2
        · exact cert_7_79 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · rcases p3 with v3|v3
          · exact cert_7_80 x src.row0 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v3 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
          · rcases p4 with v4|v4
            · exact cert_7_81 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
            · exact cert_7_84 x src.row0 src.row11 src.row12 src.row13 src.row16 src.row17 src.row18 src.row2 v4 v3 v1 v5 src.row4 src.row5 src.row6 src.row8 a702 hsh
        · exact cert_7_85 x src.row0 src.row10 src.row11 src.row12 src.row13 src.row14 src.row15 src.row17 src.row18 src.row2 v2 v1 v5 src.row4 src.row5 src.row6 src.row8 src.row9 a702 hsh

end ProximityPrize.SubmissionBinaryLower.CrossDirect6412
