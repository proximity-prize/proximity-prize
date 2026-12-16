import ProximityPrize.SubmissionBinaryLower.ExteriorLocator6407
set_option Elab.async false
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
namespace ProximityPrize.SubmissionBinaryLower.LocatorData6438
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
def wd (n : ℕ) : BF64 := BF64.ofBitVec (BitVec.ofNat 64 n)
def sqn : ℕ → BF64 → BF64
| 0, x => x
| n+1, x => sqn n (x*x)
def dot (a b : List BF64) : BF64 := (List.zipWith (· * ·) a b).sum
def coeffs : List BF64 := [wd 0xd1a5130963a5418d, wd 0xe4eb500ca8e7e954, wd 0x60b3545d0fa0453e, wd 0x5b97c47763182a81, wd 0x57ae11b595aedc48, wd 0x89ac285eb45d26d2, wd 0xabe6d8e0784ce5e9, wd 0x2475e42db56f0e73, wd 0xe50fb9e2a4a1585f, wd 0x242a2b93ad08b51d, wd 0x572a9b3e30ef6c7b, wd 0x1470bb80d5899af, wd 0xcae13fee7303b66b, wd 0x78f2133006bd2ed8, wd 0xe2b6511b9f9100c5, wd 0x8b6bbf6fe1aa8b3e, wd 0xdcc642072daeec7c, wd 0x1738901e6edc6283, wd 0x7841208c6a88ed24, wd 0xceba108d363f63e, wd 0xac2945c98e28485c, wd 0x1]
def weights : List BF64 := [wd 0x4d179bd041c4c3f6, wd 0xf021d79702458d96, wd 0x71fee5027c35f673, wd 0x771d0d984828d7d1, wd 0x4a275e2a916db97e, wd 0x9f21824423e31d8b, wd 0x70dd1c00e0703906, wd 0xc5d610bdaf586538, wd 0x1e505f3e8d6e05ec, wd 0x5b0f253cb78430c8, wd 0x2ae6eea9d15cfe51, wd 0x1d68523397481c11, wd 0xdd23242b3a2bd1d2, wd 0x83c5725094104f9f, wd 0x12d4fafa78f1d8ec, wd 0x5a2a7323fc270a0, wd 0xb1edf124bcfc21ef, wd 0x8264208aabb0655, wd 0x7c0c1750edf141ae, wd 0xc791b4db8ab05ee0, wd 0x48cca03a45a2582c, wd 0x5b39fae07a2a5c0, wd 0xb0dbe5190f55b8eb, wd 0xdd9d824f4c9a9904, wd 0x3f398c2b46c86f6f, wd 0x5fabb5c55c3b4b9f, wd 0x1d2cbebec16e7889, wd 0x81b22c4a3ba8d7e0, wd 0xa8b016f668f14895, wd 0x1c2d6eb9f9c452e9, wd 0xe2683c629afc3d3a]
def column (k : ℕ) : List BF64 :=
  if k < 21 then List.replicate k 0 ++ (coeffs.take 11).map (sqn k)
  else List.replicate (k-21) 0 ++ coeffs.map (sqn (k-21))
def row (i : ℕ) : List BF64 := (List.range 31).map fun k => ((column k)[i]?).getD 0
theorem check0 : dot weights (row 0) = wd 1 := by decide +kernel
theorem check1 : dot weights (row 1) = wd 0 := by decide +kernel
theorem check2 : dot weights (row 2) = wd 0 := by decide +kernel
theorem check3 : dot weights (row 3) = wd 0 := by decide +kernel
theorem check4 : dot weights (row 4) = wd 0 := by decide +kernel
theorem check5 : dot weights (row 5) = wd 0 := by decide +kernel
theorem check6 : dot weights (row 6) = wd 0 := by decide +kernel
theorem check7 : dot weights (row 7) = wd 0 := by decide +kernel
theorem check8 : dot weights (row 8) = wd 0 := by decide +kernel
theorem check9 : dot weights (row 9) = wd 0 := by decide +kernel
theorem check10 : dot weights (row 10) = wd 0 := by decide +kernel
theorem check11 : dot weights (row 11) = wd 0 := by decide +kernel
theorem check12 : dot weights (row 12) = wd 0 := by decide +kernel
theorem check13 : dot weights (row 13) = wd 0 := by decide +kernel
theorem check14 : dot weights (row 14) = wd 0 := by decide +kernel
theorem check15 : dot weights (row 15) = wd 0 := by decide +kernel
theorem check16 : dot weights (row 16) = wd 0 := by decide +kernel
theorem check17 : dot weights (row 17) = wd 0 := by decide +kernel
theorem check18 : dot weights (row 18) = wd 0 := by decide +kernel
theorem check19 : dot weights (row 19) = wd 0 := by decide +kernel
theorem check20 : dot weights (row 20) = wd 0 := by decide +kernel
theorem check21 : dot weights (row 21) = wd 0 := by decide +kernel
theorem check22 : dot weights (row 22) = wd 0 := by decide +kernel
theorem check23 : dot weights (row 23) = wd 0 := by decide +kernel
theorem check24 : dot weights (row 24) = wd 0 := by decide +kernel
theorem check25 : dot weights (row 25) = wd 0 := by decide +kernel
theorem check26 : dot weights (row 26) = wd 0 := by decide +kernel
theorem check27 : dot weights (row 27) = wd 0 := by decide +kernel
theorem check28 : dot weights (row 28) = wd 0 := by decide +kernel
theorem check29 : dot weights (row 29) = wd 0 := by decide +kernel
theorem check30 : dot weights (row 30) = wd 0 := by decide +kernel
end ProximityPrize.SubmissionBinaryLower.LocatorData6438
