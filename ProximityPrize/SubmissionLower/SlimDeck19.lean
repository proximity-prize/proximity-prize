import ProximityPrize.SubmissionLower.LedgerDeck19
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
namespace Aster71.Contact
open Swell Swell.MarkMove18
/- The first 323 bits contain fixed-width parameters and two presence flags.
   The following optional fields have 70 and 71 bits, then come n pairs of
   widths 21 and 32. All decoded bundles go through the original checks. -/
def slim19(x:ℕ):Bundle:=
 let n:=(x >>> 311)%1024
 let a:=((x >>> 321)%2)*70
 let b:=((x >>> 322)%2)*71
 let y:=x >>> 323
 let z:=y >>> (a+b)
 ⟨⟨x%4194304,(x >>> 22)%1048576,(x >>> 42)%4194304,
   (x >>> 64)%4194304,(x >>> 86)%32768,(x >>> 101)%32,
   ⟨(x >>> 106)%2417851639229258349412352,
   y%(1 <<< a),(y >>> a)%(1 <<< b)⟩⟩,
  ⟨(x >>> 187)%4951760157141521099596496896,(x >>> 279)%4294967296,
  (List.range n).map (fun i=>
   let u:=z >>> (53*i)
   (u%2097152,(u >>> 21)%4294967296))⟩⟩
end Aster71.Contact
