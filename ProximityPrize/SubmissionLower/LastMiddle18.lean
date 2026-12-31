import ProximityPrize.SubmissionLower.BudgetDone18
import ProximityPrize.SubmissionLower.Completed18
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark
open scoped Classical Pointwise
theorem npy3(done:Window18.Complete)
  {r:I→K}{g:Decoders}{t:Finset K}{B V:Polynomial K}
  {F:Decoders}{a:ℕ}{w:K}(ch:Chord r g t B V F a w)
  (hc:264940000000000000=t.card)
  (hm:∀z∈t,178295≤(marks r (g z)).card)
  (lo:a+953≤B.natDegree)(hi:B.natDegree+a≤1074):False:=by
 let k₁:=AlgebraicClosure K
 let E₁:=FractionRing (Polynomial k₁)
 let inc:=algebraMap K k₁
 let _:CharP k₁ 2130706433:=charP_of_injective_ringHom inc.injective 2130706433
 let _:CharP E₁ 2130706433:=
  charP_of_injective_ringHom (lifted E₁ (F:=k₁)).injective 2130706433
 let _:Infinite E₁:=Infinite.of_injective (algebraMap (Polynomial k₁) E₁)
  (IsFractionRing.injective ..)
 have hdeg (z) (hz:z∈t):(g z).natDegree≤132145:=(ch.degree z hz).trans (by omega)
 let f:Family:=⟨r,g,t,by omega,hm,fun {z} hz=>(hdeg z hz).trans (by decide),ch.inj⟩
 have fit:Fits f 132145:=hdeg
 obtain⟨u⟩:=Entry.realized (E:=E₁) inc f (fun {z} hz=>hdeg z hz)
 obtain⟨R,hR,hq⟩:=complete_launch inc f fit u
 have pkt:Packet18 E₁ inc f R u:=⟨hc.symm,⟨B,V,F,a,w,ch,lo,hi⟩,fit,hR,hq⟩
 obtain⟨G,h⟩:=pkt.minimize
 exact h.seal (done h) Vector18.tables_done
end Aster71.Contact
end
