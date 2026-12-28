import ProximityPrize.SubmissionBinaryLower.PolyJoint73
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace ProximityPrize.SubmissionBinaryLower.ucG.uzx
open ucw Polynomial ProximityPrize.SubmissionBinaryLower.ucG.utT
variable {F:Type} [Field F] [CharP F 2] (η:BF64 →+* F) (x y:F)
def m012:Table:=[(0,0,elt 0x7267c99ff0c5f4cc),(1,0,elt 0x83a224933e3497f7),(2,0,elt 0x703d6a877c8f41d0),(3,0,elt 0xe55464842da5fd6d),(4,0,elt 0xf9f07a64c49ba793),(5,0,elt 0x42efbc10536cc21e),(6,0,elt 0x7654e4c16097668a),(7,0,elt 0x224f55482d2e37d9)]
private def ak:Table:=[(0,0,elt 0x4405ae2e1594e65d),(1,0,elt 0xff88ae6cfb2e1bcf),(2,0,elt 0x422091d058bc4e67)]
private def a8:Table:=[(0,0,elt 0x3d083903e887ec5),(1,0,elt 0x332844182131b941),(2,0,elt 0x35415a5696141407),(3,0,elt 0x7fbcfa9c4bd025d4),(4,0,elt 0x7108c9bc03928438),(5,0,elt 0xc7f2f718fc86b21d),(6,0,elt 0xd4a183cdc23c410),(7,0,elt 0xfebdd2750ce1136b),(8,0,elt 0x11644292af2a30ca),(9,0,elt 0x54fb8f1fb8b08365)]
private theorem a9: times ak m012=a8:=by decide +kernel
def K0r:Table:=[(0,0,elt 0x9ab3ad936290a4ff),(1,0,elt 0x3f748f5c00dcb494),(2,0,elt 0xd172166574e085b7),(3,0,elt 0xe8bd691fb061fd79),(4,0,elt 0x49d9b635d01712b5),(5,0,elt 0x7c14bbf08f288f23),(6,0,elt 0x923e77fa86d796b6),(7,0,elt 0x535039994007e5eb)]
private def ab:Table:=[(0,0,elt 0x9fd7a9cc77db80ee),(1,0,elt 0x714ed432dfbfc33e),(2,0,elt 0x8b0e818a03e7eaa1)]
private def a7:Table:=[(0,0,elt 0xae07009aed98de29),(1,0,elt 0xb7da3ee2b2cb9ef1),(2,0,elt 0x7159fef8968f0fc9),(3,0,elt 0x9003eed070b88d52),(4,0,elt 0xdd252ada3a018cd8),(5,0,elt 0x8470a5cf3bc45c8),(6,0,elt 0x1fc8006b6489eec8),(7,0,elt 0xae7977f1bde0c9c4),(8,0,elt 0xf7457c907e1469a1),(9,0,elt 0x4565f830f56ccc1c)]
private theorem al: times ab K0r=a7:=by decide +kernel
def K0p:Table:=[(0,0,elt 0x5174d786d9988f5f),(1,0,elt 0xfcb820b38058ec42),(2,0,elt 0xcc8be5fe37b4e3eb),(3,0,elt 0xbf2dd0b89276fca9),(4,0,elt 0xcf216e6f42ef1916),(5,0,elt 0x768a28249cdd4de2),(6,0,elt 0xb7429202fa1dfee8),(7,0,elt 0x129b07af93026feb)]
private def am:Table:=[(0,0,elt 0x41bad2a65282354d),(1,0,elt 0xa1ede550dc20f15b),(2,0,elt 0x1042d1ba32536a72)]
private def ai:Table:=[(0,0,elt 0x6af1bad5d768f944),(1,0,elt 0x55595487222971bf),(2,0,elt 0x5d59b655a5196efc),(3,0,elt 0x959ba3d2f555aceb),(4,0,elt 0x4ace8969d428194d),(5,0,elt 0xdad2b4ab1d6bbcb0),(6,0,elt 0x623162aa798e79c0),(7,0,elt 0xf7fcbe288c05fb92),(8,0,elt 0xe6213e02d13e596b),(9,0,elt 0x119e772f4ddc4f79)]
private theorem ao: times am K0p=ai:=by decide +kernel
def K0s:Table:=[(0,0,elt 0xe1f82c01ffa72c14),(1,0,elt 0x238af49937f553bb),(2,0,elt 0xc97b340f422e9507),(3,0,elt 0xdd6b2be9ce4a1afa),(4,0,elt 0xa4892508b8258bd),(5,0,elt 0x936a7c3123ec4bfd),(6,0,elt 0x6eb26f26d20880c1),(7,0,elt 0xd657dfd76e3a2f08)]
private def ap:Table:=[(0,0,elt 0x5f0a956780a01543)]
private def aj:Table:=[(0,0,elt 0xc72639df047859a9),(1,0,elt 0xd1ab2e7db1d3560f),(2,0,elt 0x194112fba5827532),(3,0,elt 0x7a24b79ece3d046d),(4,0,elt 0xe6e36a0fedbb11ad),(5,0,elt 0x156749ef12514b65),(6,0,elt 0x70b37afdc1245318),(7,0,elt 0xa7381bac3d04213d)]
private theorem aq: times ap K0s=aj:=by decide +kernel
private theorem eqsum: (join aj (join ai (join a7 (join a8 []))))=[(0,0,1)]:=by decide +kernel
theorem uAd6 (aB:kze η x y m012=0)
 (aA:kze η x y K0r=0)
 (aw:kze η x y K0p=0)
 (av:kze η x y K0s=0)
 : False:=by
 have t:=congrArg (kze η x y) eqsum
 rw[join_eq,←aq,times_eq,av,mul_zero,zero_add,join_eq,←ao,times_eq,aw,mul_zero,zero_add,join_eq,←al,times_eq,aA,mul_zero,zero_add,join_eq,←a9,times_eq,aB,mul_zero,zero_add,kze,kze,kze,map_one,pow_zero,pow_zero,mul_one,mul_one,add_zero] at t
 exact zero_ne_one t
end ProximityPrize.SubmissionBinaryLower.ucG.uzx
