import ProximityPrize.SubmissionLower.QuinticRows
set_option linter.all false

set_option Elab.async false

namespace PackedQuinticQuinticPanel3N4

private def read (bits packet i : Nat) : Nat :=
  (packet >>> (i*bits)) % (1 <<< bits)

private def up (signed factor : Nat) : Nat :=
  if signed % 2 = 0 then signed/2*factor else 0
private def down (signed factor : Nat) : Nat :=
  if signed % 2 = 1 then signed/2*factor else 0

def atIndex (n block step ob rb mb ab bb cb eb fb header data i : Nat) : Nat :=
  if i<n then
    let j := i%block
    let h := read (ob+rb+mb+ab+bb+cb+eb+fb) header (i/block)
    let off := read ob h 0
    let h := h >>> ob
    let r := read rb h 0
    let h := h >>> rb
    let v := read mb h 0
    let h := h >>> mb
    let a := read ab h 0
    let h := h >>> ab
    let b := read bb h 0
    let h := h >>> bb
    let c := read cb h 0
    let h := h >>> cb
    let e := read eb h 0
    let f := h >>> eb
    let q2 := step*step
    let q3 := step*q2
    let q4 := step*q3
    let d := 120*step*q4
    let residual := (data >>> (off+j*r)) % (1 <<< r)
    let p := ((((up f 1*j + up e step)*j + up c q2)*j + up b q3)*j + up a q4)*j
    let m := ((((down f 1*j + down e step)*j + down c q2)*j + down b q3)*j + down a q4)*j
    ((residual*d+up v d+p)-(down v d+m))/d
  else 0

end PackedQuinticQuinticPanel3N4
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 36000000
set_option maxRecDepth 30000
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Certificate.Data
def parcel3_12 : WindowRows :=
  ⟨⟨⟨0,fun _ => 0,fun _ => 0⟩,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0⟩,
⟨⟨0,fun _ => 0,fun _ => 0⟩,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0⟩,
⟨⟨0,entry 27 0x5f5ebcd,entry 23 0x29485c8347d8⟩,entry 28 0x8ca2397,entry 34 0x2e9f7a891,entry 15 0x4001⟩,
(PackedQuinticQuinticPanel3N4.atIndex 1025 48 9 13 5 35 37 34 32 29 25 0x5b79d37a6d5f4004998e00959a200887e7702e24014c4272ed11968de4feb1d530000f8c8002f9e40094caa40834b1f913da97a4858967377044ec0120e7808a35230309d7a803c492bbc5a83c24b95ad4c33aa10b000010f8000ea8c003909bc08d7a15719aac6012548ff30081c08004c490023f4d900c0db90028c65a24724053191489cd8a320d20000026800067240005a55408a9a2611fb5e85a44f76a3f061330000004a00014f100007ea40228adc848a5c748813211118682c90000012800047bc00087b4008b7e6c3257ad27f24950528b4130c000003e000114f0003acaa0239a36eca1a7845791768bcac86ba000000300004fb400154e88092eb48d2b6cb52304220782d60adc00000600001889000731e00264a3284ba30640f0f884244c86ae00000160000746c0025a1c00a16b4c731d1fb34239d8e9e0e12a000000d000027a7000c4aa402b0d4a2cd52986d88d510ab9182a500000520000dc7c0040c7200ba56d333904c5d7a305da6c5e127c000022c00052270015de8e0334bcd6cf459494b8ac7a732d849900000fc00021024007af7600e7261a1419df270c257e06080124c0000880000ef4d002e24580433893f51b32545207dbd955e068a000058e000803bc01346920148b191b4cf888c4218e072f4a29ec00050b8005ba5f009d017006dd6b8ad53576a33846cf154b8e66000953e007b86d407f9ecd02d899ff5606999a1409b09dde65914305eca17c6973b94a0fbc484fae939e30aa920780005f9f46e000 0x20738747d3600dde9ebd716cc91aaa21f63704bd6f4abb53da6952e3efb42f9494e871d030fdc8c9e84991e09e4850ebc30a36e000000000000ed66095d707f9606d7ef9e5e72c9afd65c18255cb968a58e162d596d6b35c9d7a7609589763c9931653994964918e3622d8255ef17585c116ca5acd6c85c3178160958f1675dac36e65c3571a5bfd6ab182500416b859194918b837b736b66626060616365696b6f7173737372706e6b68666463626364676b71777d838789867e6b1bcd488166f97a12844d87d98697821f7bc274956d7166f961a25db35b4f5a775b0f5ce65fb8633166f96ab46e08709f7234729071926f386b9a66f961c15c8a58235593561e5b4f66f76cef66f957e542da2b621571056100000a902acf66f904a49144924a49224a49244924948a6dc8d900000c6c14e91a401d201e231dcd1c901ac818c416c014e913631241118f114d117611fa12c913cc14e91606170917d9185e188618441792167014e91314110f0f0b0d430c060bb00cb30f9314e91d6829d53b13521d700a960fc581ffd114e956a55955156aba9abe96955919200038fc00e0000454000000005401555088900104929249229249244929144a6db691d007f7fb487e0937236da49249249249b69b49a4d249249aa55455beaa55555aa556aea91fe801f9f4ee16aaa9a5a56aaa959555aa991bffaabbafaeaaaebaaaffea16aaa9555556a956aaa6fff90e6db6b6c92492496db6d9248db725dbeff4021d2a56939460e735ae739cf73df08420f7b9cd6b5ac635cf8ce95b566e00b665fd3b3566bf6694c911a24389163ca993e8d3a9529d19f324c7890a0c2891e654b993672ebc72cc000865bfc5a9973ba6dca68bb03de1b7f694c9187b09622c919f35e6fee7ddd3ce7b0f65e7bbc742dfdadb35628bf1782f561acedbfbd98852ce90576b3b5ce6837f0000001c6f845f9f40efcb321395044b33087ccb1043c11e823638757867d7d0bf3e81634fc29e8e050c4589f5b1141aea296008565530b58a217e7d032379c68c228d85a21b949c3774046dbc50d5770197d3a2fcfa0581cf89fff81202d8209bdc3cb11877adf100e0425c5545f9f40fc9522a504270ed0528a53af94567667df1a0a066a4c80bf3e8)⟩

theorem spot3_12 : WindowRows.Booked 3 12087628 Interval.bill3 b3_12 :=
  ⟨parcel3_12,by decide +kernel⟩

end Iris71.Certificate.Corridor.Auction
