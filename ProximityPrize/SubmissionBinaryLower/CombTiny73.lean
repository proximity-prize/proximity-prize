import ProximityPrize.SubmissionBinaryLower.PolyJoint73
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace ProximityPrize.SubmissionBinaryLower.ucG.uzx
open ucw Polynomial ProximityPrize.SubmissionBinaryLower.ucG.utT
private def _ut (n w:ℕ):Table:=
 Nat.rec (motive:=fun _=>ℕ->Table) (fun _=>[])
  (fun _ ih w=>(w>>>70&&&63,w>>>64&&&63,elt (w&&&0xffffffffffffffff))::ih (w>>>76)) n w
variable {F:Type} [Field F] [CharP F 2] (η:BF64 →+* F) (x y:F)
def m012:Table:=_ut 8 0x1c0224f55482d2e37d91807654e4c16097668a14042efbc10536cc21e100f9f07a64c49ba7930c0e55464842da5fd6d080703d6a877c8f41d004083a224933e3497f70007267c99ff0c5f4cc
private def wm012:Table:=_ut 3 0x80422091d058bc4e67040ff88ae6cfb2e1bcf0004405ae2e1594e65d
private def pm012:Table:=_ut 10 0x24054fb8f1fb8b0836520011644292af2a30ca1c0febdd2750ce1136b1800d4a183cdc23c410140c7f2f718fc86b21d1007108c9bc039284380c07fbcfa9c4bd025d408035415a5696141407040332844182131b94100003d083903e887ec5
private theorem eqm012: times wm012 m012 = pm012:=by decide +kernel
def m123r:Table:=_ut 8 0x1c0535039994007e5eb180923e77fa86d796b61407c14bbf08f288f2310049d9b635d01712b50c0e8bd691fb061fd79080d172166574e085b70403f748f5c00dcb4940009ab3ad936290a4ff
private def wm123r:Table:=_ut 3 0x808b0e818a03e7eaa1040714ed432dfbfc33e0009fd7a9cc77db80ee
private def pm123r:Table:=_ut 10 0x2404565f830f56ccc1c200f7457c907e1469a11c0ae7977f1bde0c9c41801fc8006b6489eec814008470a5cf3bc45c8100dd252ada3a018cd80c09003eed070b88d520807159fef8968f0fc9040b7da3ee2b2cb9ef1000ae07009aed98de29
private theorem uCAd: times wm123r m123r = pm123r:=by decide +kernel
def m234rr:Table:=_ut 8 0x1c0129b07af93026feb180b7429202fa1dfee8140768a28249cdd4de2100cf216e6f42ef19160c0bf2dd0b89276fca9080cc8be5fe37b4e3eb040fcb820b38058ec420005174d786d9988f5f
private def uD1s:Table:=_ut 3 0x801042d1ba32536a72040a1ede550dc20f15b00041bad2a65282354d
private def uBBB:Table:=_ut 10 0x240119e772f4ddc4f79200e6213e02d13e596b1c0f7fcbe288c05fb92180623162aa798e79c0140dad2b4ab1d6bbcb01004ace8969d428194d0c0959ba3d2f555aceb0805d59b655a5196efc04055595487222971bf0006af1bad5d768f944
private theorem uCAe: times uD1s m234rr = uBBB:=by decide +kernel
def uAiM:Table:=_ut 8 0x1c0d657dfd76e3a2f081806eb26f26d20880c1140936a7c3123ec4bfd1000a4892508b8258bd0c0dd6b2be9ce4a1afa080c97b340f422e9507040238af49937f553bb000e1f82c01ffa72c14
private def uD1u:Table:=_ut 1 0x5f0a956780a01543
private def uBBD:Table:=_ut 8 0x1c0a7381bac3d04213d18070b37afdc1245318140156749ef12514b65100e6e36a0fedbb11ad0c07a24b79ece3d046d080194112fba5827532040d1ab2e7db1d3560f000c72639df047859a9
private theorem uCAi: times uD1u uAiM = uBBD:=by decide +kernel
private theorem eqsum: (join uBBD (join uBBB (join pm123r (join pm012 [])))) = [(0,0,1)]:=by decide +kernel
theorem uAd6 (hm012:atPoint η x y m012=0)
 (hm123r:atPoint η x y m123r=0)
 (hm234rr:atPoint η x y m234rr=0)
 (hm345rrr:atPoint η x y uAiM=0)
 : False:=by
 have t:=congrArg (atPoint η x y) eqsum
 rw[join_eq,<-uCAi,times_eq,hm345rrr,mul_zero,zero_add,join_eq,<-uCAe,times_eq,hm234rr,mul_zero,zero_add,join_eq,<-uCAd,times_eq,hm123r,mul_zero,zero_add,join_eq,<-eqm012,times_eq,hm012,mul_zero,zero_add,atPoint,atPoint,atPoint,map_one,pow_zero,pow_zero,mul_one,mul_one,add_zero] at t
 exact zero_ne_one t
end ProximityPrize.SubmissionBinaryLower.ucG.uzx
