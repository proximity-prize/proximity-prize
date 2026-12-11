import ProximityPrize.SubmissionBinaryLower.BetaKernelSparseCore6410
import ProximityPrize.SubmissionBinaryLower.BetaKernelPureRegularRows
import ProximityPrize.SubmissionBinaryLower.BetaMarked6410

set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel6410.PureRegular

open BetaKernel6410 BetaKernel.Table.pureRegular

def baseRows : Array BetaKernel6410.Row := #[
  ⟨[(0, 1), (14, -1), (15, -1), (16, -1), (17, -1)], false⟩,
  ⟨[(14, -1), (15, -1), (16, -1), (17, -1), (32, 1), (33, 1), (34, 1), (42, 1)], false⟩,
  ⟨[(16, -1), (33, 1)], false⟩,
  ⟨[(17, -1), (34, 1)], false⟩,
  ⟨[(0, 10485745), (24, -2097152), (25, -1048576), (26, 1048576), (27, 10485760), (30, 8388608), (31, 4194304), (62, -4194304)], false⟩,
  ⟨[(17, -1)], false⟩,
  ⟨[(19, -1)], false⟩,
  ⟨[(25, -1)], false⟩,
  ⟨[(42, -1)], false⟩,
  ⟨[(3, 1), (14, -2097152)], true⟩,
  ⟨[(4, 1), (15, -2097152)], true⟩,
  ⟨[(1, 1), (62, -1048575)], true⟩,
  ⟨[(0, -1070573), (1, 1), (19, 2097152), (20, -2097152), (21, -6291456), (22, -10485760)], false⟩,
  ⟨[(2, 1), (25, -2097152)], false⟩,
  ⟨[(0, 57671610), (1, -19), (2, 15), (3, -14), (4, -10), (5, -10), (6, -10), (14, 8388608), (15, 8388608), (16, 33554432), (17, 71303168), (20, 10485760), (21, 31457280), (22, 52428800), (32, -6291456), (33, -10485760), (34, -10485760)], false⟩,
  ⟨[(0, 5242874), (1, -1)], false⟩,
  ⟨[(0, 5242874), (1, -1), (2, 1)], false⟩,
  ⟨[(3, -1)], false⟩,
  ⟨[(5, -1)], false⟩,
  ⟨[(6, -1)], false⟩,
  ⟨[(0, -45000), (5, 3), (6, 1)], false⟩,
  ⟨[(3, -1), (4, -1), (7, 1)], true⟩,
  ⟨[(0, 5242874), (1, -1), (8, 1)], true⟩,
  ⟨[(0, -1048576), (7, 4), (8, 3)], false⟩,
  ⟨[(9, 1)], true⟩,
  ⟨[(10, 1), (25, -2097152)], true⟩,
  ⟨[(0, 2097152), (11, 1), (26, -2097152)], true⟩,
  ⟨[(12, 1), (23, -5242880), (24, -2097152), (30, -2097152), (31, 4194304)], true⟩,
  ⟨[(10, -1), (11, -1), (12, 2)], true⟩,
  ⟨[(0, 2097152), (13, 1), (23, -1048576), (27, -2097152), (30, -2097152)], true⟩,
  ⟨[(3, -4), (5, 27), (7, -9), (10, 3), (13, -10)], false⟩
]

def totRow2520 : BetaKernel6410.Row :=
  ⟨[(0, -5516007071693), (1, 1000000), (3, 2732539), (4, 1366210), (5, -982379), (6, 1)], false⟩

def roomSRow : BetaKernel6410.Row :=
  ⟨[(0, 930342225), (2, -2700), (3, -2100), (4, -2100), (6, -2100)], false⟩

def roomCRow : BetaKernel6410.Row :=
  ⟨[(0, 930342226), (2, -2699), (3, -2100), (4, -2100), (6, -2100), (8, -1)], false⟩

def shearRow : BetaKernel6410.Row :=
  ⟨[(0, -249874870576), (2, -148552), (3, 2045883), (4, 1022724), (5, -1078414), (6, 5), (8, 1000000)], false⟩

private theorem leaf_roomS (x : ℕ → ℚ) (hx : x 0 = 1)
    (hb : Satisfies baseRows x) (ht : totRow2520.Holds x) (hs : roomSRow.Holds x) : False := by
  apply positive_constant x hx 165941338485565 (by decide)
  exact checked_nonpos x (baseRows ++ #[totRow2520] ++ #[roomSRow])
    [(0, 1221691493580800), (1, 333188589158400), (2, 222125726105600), (3, 222125726105600),
     (5, 1999131534950400), (6, 555314315264000), (8, 333188589158400), (9, -529589000),
     (10, -529589000), (12, 264794500), (14, 52958900), (16, 1128575400), (17, 2343199630),
     (18, 3709027760), (20, 2025221830), (31, 1870), (32, 712207)]
    [(0, 165941338485565)]
    ((hb.append (Satisfies.singleton ht)).append (Satisfies.singleton hs)) (by decide +kernel)

private theorem leaf_roomC (x : ℕ → ℚ) (hx : x 0 = 1)
    (hb : Satisfies baseRows x) (ht : totRow2520.Holds x) (hs : roomCRow.Holds x) : False := by
  apply positive_constant x hx 165941339197772 (by decide)
  exact checked_nonpos x (baseRows ++ #[totRow2520] ++ #[roomCRow])
    [(0, 1221691493580800), (1, 333188589158400), (2, 222125726105600), (3, 222125726105600),
     (5, 1999131534950400), (6, 555314315264000), (8, 333188589158400), (9, -529589000),
     (10, -529589000), (12, 264794500), (14, 52958900), (16, 1127863193), (17, 2343199630),
     (18, 3709027760), (20, 2025221830), (22, 712207), (31, 1870), (32, 712207)]
    [(0, 165941339197772)]
    ((hb.append (Satisfies.singleton ht)).append (Satisfies.singleton hs)) (by decide +kernel)

private theorem leaf_shear (x : ℕ → ℚ) (hx : x 0 = 1)
    (hb : Satisfies baseRows x) (ht : totRow2520.Holds x) (hs : shearRow.Holds x) : False := by
  apply positive_constant x hx 18496405841367795093 (by decide)
  exact checked_nonpos x (baseRows ++ #[totRow2520] ++ #[shearRow])
    [(4, 865795270312500), (7, 150195862781862871040), (11, -3463184384000000),
     (13, 361278666773480), (17, 2165668807154286), (18, 8052519286161439),
     (19, 13191189844), (21, 3896078716406250), (22, -2432001365000000),
     (25, -865795270312500), (26, 432897635156250), (27, -865795270312500),
     (28, 432897635156250), (29, 4328976351562500), (30, 432897635156250),
     (31, 1031183019), (32, 2432001365)]
    [(0, 18496405841367795093)]
    ((hb.append (Satisfies.singleton ht)).append (Satisfies.singleton hs)) (by decide +kernel)

def TotalFail6410 (x : ℕ → ℚ) : Prop := totRow2520.Holds x

def ShearFail6410 (x : ℕ → ℚ) : Prop :=
  roomSRow.Holds x ∨ roomCRow.Holds x ∨ shearRow.Holds x

theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1)
    (hb : Satisfies baseRows x) (ht : TotalFail6410 x) (hs : ShearFail6410 x) : False := by
  rcases hs with hS | hC | hSh
  · exact leaf_roomS x hx hb ht hS
  · exact leaf_roomC x hx hb ht hC
  · exact leaf_shear x hx hb ht hSh

end ProximityPrize.SubmissionBinaryLower.BetaKernel6410.PureRegular
