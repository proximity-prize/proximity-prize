import ProximityPrize.SubmissionLower.RowNodes
import ProximityPrize.SubmissionLower.Deck

set_option linter.all false
set_option Elab.async false

section
set_option maxHeartbeats 8500000
set_option maxRecDepth 42000
namespace Aster71.Bevel.Tilt
open Swell
private def A0u:List Node:=qp5649
private def A1u:List Node:=qp5650
private def A2u:List Node:=qp5651
private def A3u:List Node:=qp5652
private def A4u:List Node:=qp5653
private def A5u:List Node:=qp5654
private def A6u:List Node:=qp5655
private def A7u:List Node:=qp5656
private def A8u:List Node:=qp5657
private def A9u:List Node:=qp5658
private def A10u:List Node:=qp5659
private def A11u:List Node:=qp5660
private def A12u:List Node:=qp5661
private def A13u:List Node:=qp5662
private def A14u:List Node:=qp5663
private def A15u:List Node:=qp5664
private def A16u:List Node:=qp5665
private def A17u:List Node:=qp5666
private def A18u:Deck:=⟨12,2,25,1326333,544488,91746,245247,17999999,20744,39584811446184388147683736⟩
private theorem A19u:A18u.good:=A18u.triple [4,183493,452743,490495] 63171646 A0u 63773025 A1u 113753288 A2u (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def A20u:Deck:=⟨12,2,25,1513668,652571,114137,290673,17999999,24118,76959925575592939204081137⟩
private theorem A21u:A20u.good:=A20u.triple [4,228275,538435,581347] 69023859 A3u 69535444 A4u 123670369 A5u (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def A22u:Deck:=⟨12,2,25,611791,296575,60365,139980,4408032,9911,2959180259663839741731400⟩
private theorem A23u:A22u.good:=A22u.triple [4,120731,236211,279961] 22925289 A6u 22986900 A7u 40607097 A8u (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def A24u:Deck:=⟨12,2,25,1310671,524080,88982,236382,17999999,20770,35007846338906512597498074⟩
private theorem A25u:A24u.good:=A24u.triple [4,177965,435099,472765] 62039105 A9u 62702093 A10u 112016063 A11u (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def A26u:Deck:=⟨12,2,25,1199172,484967,80395,219061,16771396,18404,25340979794460402730590033⟩
private theorem A27u:A26u.good:=A26u.triple [4,160791,404573,438123] 57582868 A12u 58169135 A13u 103850972 A14u (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def A28u:Deck:=⟨12,2,25,1265065,504787,83529,228087,17999999,18530,30204632478435986195678706⟩
private theorem A29u:A28u.good:=A28u.triple [4,167059,421259,456175] 60894036 A15u 61550551 A16u 109976334 A17u (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem A30u:A18u.span 25 1805000 1870000 0 0 :=
  agree (xs:=qp5504) (by decide +kernel)
private theorem A31u:Affine.GradeRegion 12 6 2 25 1805000 1870000 0 0:=A18u.zone A19u (by decide) A30u
private theorem A32u:A20u.span 25 1870000 2215000 0 0 :=
  agree (xs:=qp5505) (by decide +kernel)
private theorem A33u:Affine.GradeRegion 12 6 2 25 1870000 2215000 0 0:=A20u.zone A21u (by decide) A32u
private theorem A34u:A18u.span 25 1805000 1870000 1 1 :=
  agree (xs:=qp5506) (by decide +kernel)
private theorem A35u:Affine.GradeRegion 12 6 2 25 1805000 1870000 1 1:=A18u.zone A19u (by decide) A34u
private theorem A36u:A20u.span 25 1870000 2215000 1 1 :=
  agree (xs:=qp5507) (by decide +kernel)
private theorem A37u:Affine.GradeRegion 12 6 2 25 1870000 2215000 1 1:=A20u.zone A21u (by decide) A36u
private theorem A38u:A18u.span 25 1805000 1870000 2 2 :=
  agree (xs:=qp5508) (by decide +kernel)
private theorem A39u:Affine.GradeRegion 12 6 2 25 1805000 1870000 2 2:=A18u.zone A19u (by decide) A38u
private theorem A40u:A20u.span 25 1870000 2215000 2 2 :=
  agree (xs:=qp5509) (by decide +kernel)
private theorem A41u:Affine.GradeRegion 12 6 2 25 1870000 2215000 2 2:=A20u.zone A21u (by decide) A40u
private theorem A42u:A20u.span 25 2215000 2430000 0 6 :=
  agree (xs:=qp5510) (by decide +kernel)
private theorem A43u:Affine.GradeRegion 12 6 2 25 2215000 2430000 0 6:=A20u.zone A21u (by decide) A42u
private theorem A44u:A22u.span 25 2430000 3210193 0 6 :=
  agree (xs:=qp5511) (by decide +kernel)
private theorem A45u:Affine.GradeRegion 12 6 2 25 2430000 3210193 0 6:=A22u.zone A23u (by decide) A44u
private theorem A46u:Affine.GradeRegion 12 6 2 25 1805000 3210193 0 0 :=
  (zzJ (zzR 1805000 1870000 0 0 A31u (by decide)) (zzJ (zzR 1870000 2215000 0 0 A33u (by decide)) (zzJ (zzR 2215000 2430000 0 0 A43u (by decide)) (zzR 2430000 3210193 0 0 A45u (by decide)))))
private theorem A47u:Affine.GradeRegion 12 6 2 25 1805000 3210193 0 0 :=
  A46u
private theorem A48u:Affine.GradeRegion 12 6 2 25 1805000 3210193 1 1 :=
  (zzJ (zzR 1805000 1870000 1 1 A35u (by decide)) (zzJ (zzR 1870000 2215000 1 1 A37u (by decide)) (zzJ (zzR 2215000 2430000 1 1 A43u (by decide)) (zzR 2430000 3210193 1 1 A45u (by decide)))))
private theorem A49u:Affine.GradeRegion 12 6 2 25 1805000 3210193 1 1 :=
  A48u
private theorem A50u:Affine.GradeRegion 12 6 2 25 1805000 3210193 2 2 :=
  (zzJ (zzR 1805000 1870000 2 2 A39u (by decide)) (zzJ (zzR 1870000 2215000 2 2 A41u (by decide)) (zzJ (zzR 2215000 2430000 2 2 A43u (by decide)) (zzR 2430000 3210193 2 2 A45u (by decide)))))
private theorem A51u:Affine.GradeRegion 12 6 2 25 1805000 3210193 2 2 :=
  A50u
theorem grade_a12_2_25:Affine.GradeRegion 12 6 2 25 1805000 3210193 0 2 :=
  (zzS A47u (zzS A49u A51u))
private theorem A52u:A24u.span 28526890265750010000000025 1572852 1629000 0 0 :=
  agree (xs:=qp5512) (by decide +kernel)
private theorem A53u:Affine.GradeRegion 12 6 2 28526890265750010000000025 1572852 1629000 0 0:=A24u.zone A25u (by decide) A52u
private theorem A54u:A26u.span 28526890265750010000000025 1629000 1700000 0 0 :=
  agree (xs:=qp5513) (by decide +kernel)
private theorem A55u:Affine.GradeRegion 12 6 2 28526890265750010000000025 1629000 1700000 0 0:=A26u.zone A27u (by decide) A54u
private theorem A56u:A18u.span 28526890265750010000000025 1700000 1805000 0 0 :=
  agree (xs:=qp5514) (by decide +kernel)
private theorem A57u:Affine.GradeRegion 12 6 2 28526890265750010000000025 1700000 1805000 0 0:=A18u.zone A19u (by decide) A56u
private theorem A58u:A24u.span 28526890265750010000000025 1572852 1629000 1 1 :=
  agree (xs:=qp5515) (by decide +kernel)
private theorem A59u:Affine.GradeRegion 12 6 2 28526890265750010000000025 1572852 1629000 1 1:=A24u.zone A25u (by decide) A58u
private theorem A60u:A26u.span 28526890265750010000000025 1629000 1700000 1 1 :=
  agree (xs:=qp5516) (by decide +kernel)
private theorem A61u:Affine.GradeRegion 12 6 2 28526890265750010000000025 1629000 1700000 1 1:=A26u.zone A27u (by decide) A60u
private theorem A62u:A18u.span 28526890265750010000000025 1700000 1805000 1 1 :=
  agree (xs:=qp5517) (by decide +kernel)
private theorem A63u:Affine.GradeRegion 12 6 2 28526890265750010000000025 1700000 1805000 1 1:=A18u.zone A19u (by decide) A62u
private theorem A64u:A24u.span 28526890265750010000000025 1572852 1629000 2 2 :=
  agree (xs:=qp5518) (by decide +kernel)
private theorem A65u:Affine.GradeRegion 12 6 2 28526890265750010000000025 1572852 1629000 2 2:=A24u.zone A25u (by decide) A64u
private theorem A66u:A26u.span 28526890265750010000000025 1629000 1695336 2 2 :=
  agree (xs:=qp5519) (by decide +kernel)
private theorem A67u:A26u.span 28526890265750010000000025 1695336 1700000 2 2 :=
  agree (xs:=qp5520) (by decide +kernel)
private theorem A68u:Affine.GradeRegion 12 6 2 28526890265750010000000025 1629000 1700000 2 2:=A26u.zone A27u (by decide) (Coverage.join A66u A67u)
private theorem A69u:A18u.span 28526890265750010000000025 1700000 1805000 2 2 :=
  agree (xs:=qp5521) (by decide +kernel)
private theorem A70u:Affine.GradeRegion 12 6 2 28526890265750010000000025 1700000 1805000 2 2:=A18u.zone A19u (by decide) A69u
private theorem A71u:Affine.GradeRegion 12 6 2 28526890265750010000000025 1572852 1805000 0 0 :=
  (zzJ (zzR 1572852 1629000 0 0 A53u (by decide)) (zzJ (zzR 1629000 1700000 0 0 A55u (by decide)) (zzR 1700000 1805000 0 0 A57u (by decide))))
private theorem A72u:Affine.GradeRegion 12 6 2 28526890265750010000000025 1572852 1805000 0 0 :=
  A71u
private theorem A73u:Affine.GradeRegion 12 6 2 28526890265750010000000025 1572852 1805000 1 1 :=
  (zzJ (zzR 1572852 1629000 1 1 A59u (by decide)) (zzJ (zzR 1629000 1700000 1 1 A61u (by decide)) (zzR 1700000 1805000 1 1 A63u (by decide))))
private theorem A74u:Affine.GradeRegion 12 6 2 28526890265750010000000025 1572852 1805000 1 1 :=
  A73u
private theorem A75u:Affine.GradeRegion 12 6 2 28526890265750010000000025 1572852 1805000 2 2 :=
  (zzJ (zzR 1572852 1629000 2 2 A65u (by decide)) (zzJ (zzR 1629000 1700000 2 2 A68u (by decide)) (zzR 1700000 1805000 2 2 A70u (by decide))))
private theorem A76u:Affine.GradeRegion 12 6 2 28526890265750010000000025 1572852 1805000 2 2 :=
  A75u
theorem grade_a12_2_28526890265750010000000025:Affine.GradeRegion 12 6 2 28526890265750010000000025 1572852 1805000 0 2 :=
  (zzS A72u (zzS A74u A76u))
private theorem A77u:A24u.span 28535040267510010000000025 1572852 1629000 0 0 :=
  agree (xs:=qp5522) (by decide +kernel)
private theorem A78u:Affine.GradeRegion 12 6 2 28535040267510010000000025 1572852 1629000 0 0:=A24u.zone A25u (by decide) A77u
private theorem A79u:A26u.span 28535040267510010000000025 1629000 1700000 0 0 :=
  agree (xs:=qp5523) (by decide +kernel)
private theorem A80u:Affine.GradeRegion 12 6 2 28535040267510010000000025 1629000 1700000 0 0:=A26u.zone A27u (by decide) A79u
private theorem A81u:A18u.span 28535040267510010000000025 1700000 1805000 0 0 :=
  agree (xs:=qp5524) (by decide +kernel)
private theorem A82u:Affine.GradeRegion 12 6 2 28535040267510010000000025 1700000 1805000 0 0:=A18u.zone A19u (by decide) A81u
private theorem A83u:A24u.span 28535040267510010000000025 1572852 1629000 1 1 :=
  agree (xs:=qp5525) (by decide +kernel)
private theorem A84u:Affine.GradeRegion 12 6 2 28535040267510010000000025 1572852 1629000 1 1:=A24u.zone A25u (by decide) A83u
private theorem A85u:A26u.span 28535040267510010000000025 1629000 1700000 1 1 :=
  agree (xs:=qp5526) (by decide +kernel)
private theorem A86u:Affine.GradeRegion 12 6 2 28535040267510010000000025 1629000 1700000 1 1:=A26u.zone A27u (by decide) A85u
private theorem A87u:A18u.span 28535040267510010000000025 1700000 1805000 1 1 :=
  agree (xs:=qp5527) (by decide +kernel)
private theorem A88u:Affine.GradeRegion 12 6 2 28535040267510010000000025 1700000 1805000 1 1:=A18u.zone A19u (by decide) A87u
private theorem A89u:A24u.span 28535040267510010000000025 1572852 1629000 2 2 :=
  agree (xs:=qp5528) (by decide +kernel)
private theorem A90u:Affine.GradeRegion 12 6 2 28535040267510010000000025 1572852 1629000 2 2:=A24u.zone A25u (by decide) A89u
private theorem A91u:A26u.span 28535040267510010000000025 1629000 1691061 2 2 :=
  agree (xs:=qp5529) (by decide +kernel)
private theorem A92u:A26u.span 28535040267510010000000025 1691061 1700000 2 2 :=
  agree (xs:=qp5530) (by decide +kernel)
private theorem A93u:Affine.GradeRegion 12 6 2 28535040267510010000000025 1629000 1700000 2 2:=A26u.zone A27u (by decide) (Coverage.join A91u A92u)
private theorem A94u:A18u.span 28535040267510010000000025 1700000 1805000 2 2 :=
  agree (xs:=qp5531) (by decide +kernel)
private theorem A95u:Affine.GradeRegion 12 6 2 28535040267510010000000025 1700000 1805000 2 2:=A18u.zone A19u (by decide) A94u
private theorem A96u:Affine.GradeRegion 12 6 2 28535040267510010000000025 1572852 1805000 0 0 :=
  (zzJ (zzR 1572852 1629000 0 0 A78u (by decide)) (zzJ (zzR 1629000 1700000 0 0 A80u (by decide)) (zzR 1700000 1805000 0 0 A82u (by decide))))
private theorem A97u:Affine.GradeRegion 12 6 2 28535040267510010000000025 1572852 1805000 0 0 :=
  A96u
private theorem A98u:Affine.GradeRegion 12 6 2 28535040267510010000000025 1572852 1805000 1 1 :=
  (zzJ (zzR 1572852 1629000 1 1 A84u (by decide)) (zzJ (zzR 1629000 1700000 1 1 A86u (by decide)) (zzR 1700000 1805000 1 1 A88u (by decide))))
private theorem A99u:Affine.GradeRegion 12 6 2 28535040267510010000000025 1572852 1805000 1 1 :=
  A98u
private theorem A100u:Affine.GradeRegion 12 6 2 28535040267510010000000025 1572852 1805000 2 2 :=
  (zzJ (zzR 1572852 1629000 2 2 A90u (by decide)) (zzJ (zzR 1629000 1700000 2 2 A93u (by decide)) (zzR 1700000 1805000 2 2 A95u (by decide))))
private theorem A101u:Affine.GradeRegion 12 6 2 28535040267510010000000025 1572852 1805000 2 2 :=
  A100u
theorem grade_a12_2_28535040267510010000000025:Affine.GradeRegion 12 6 2 28535040267510010000000025 1572852 1805000 0 2 :=
  (zzS A97u (zzS A99u A101u))
private theorem A102u:A28u.span 28878890262550010000000025 1572852 1629000 0 0 :=
  agree (xs:=qp5532) (by decide +kernel)
private theorem A103u:Affine.GradeRegion 12 6 2 28878890262550010000000025 1572852 1629000 0 0:=A28u.zone A29u (by decide) A102u
private theorem A104u:A26u.span 28878890262550010000000025 1629000 1700000 0 0 :=
  agree (xs:=qp5533) (by decide +kernel)
private theorem A105u:Affine.GradeRegion 12 6 2 28878890262550010000000025 1629000 1700000 0 0:=A26u.zone A27u (by decide) A104u
private theorem A106u:A18u.span 28878890262550010000000025 1700000 1805000 0 0 :=
  agree (xs:=qp5534) (by decide +kernel)
private theorem A107u:Affine.GradeRegion 12 6 2 28878890262550010000000025 1700000 1805000 0 0:=A18u.zone A19u (by decide) A106u
private theorem A108u:A28u.span 28878890262550010000000025 1572852 1629000 1 1 :=
  agree (xs:=qp5535) (by decide +kernel)
private theorem A109u:Affine.GradeRegion 12 6 2 28878890262550010000000025 1572852 1629000 1 1:=A28u.zone A29u (by decide) A108u
private theorem A110u:A26u.span 28878890262550010000000025 1629000 1700000 1 1 :=
  agree (xs:=qp5536) (by decide +kernel)
private theorem A111u:Affine.GradeRegion 12 6 2 28878890262550010000000025 1629000 1700000 1 1:=A26u.zone A27u (by decide) A110u
private theorem A112u:A18u.span 28878890262550010000000025 1700000 1805000 1 1 :=
  agree (xs:=qp5537) (by decide +kernel)
private theorem A113u:Affine.GradeRegion 12 6 2 28878890262550010000000025 1700000 1805000 1 1:=A18u.zone A19u (by decide) A112u
private theorem A114u:A28u.span 28878890262550010000000025 1572852 1629000 2 2 :=
  agree (xs:=qp5538) (by decide +kernel)
private theorem A115u:Affine.GradeRegion 12 6 2 28878890262550010000000025 1572852 1629000 2 2:=A28u.zone A29u (by decide) A114u
private theorem A116u:A26u.span 28878890262550010000000025 1629000 1700000 2 2 :=
  agree (xs:=qp5539) (by decide +kernel)
private theorem A117u:Affine.GradeRegion 12 6 2 28878890262550010000000025 1629000 1700000 2 2:=A26u.zone A27u (by decide) A116u
private theorem A118u:A18u.span 28878890262550010000000025 1700000 1805000 2 2 :=
  agree (xs:=qp5540) (by decide +kernel)
private theorem A119u:Affine.GradeRegion 12 6 2 28878890262550010000000025 1700000 1805000 2 2:=A18u.zone A19u (by decide) A118u
private theorem A120u:Affine.GradeRegion 12 6 2 28878890262550010000000025 1572852 1805000 0 0 :=
  (zzJ (zzR 1572852 1629000 0 0 A103u (by decide)) (zzJ (zzR 1629000 1700000 0 0 A105u (by decide)) (zzR 1700000 1805000 0 0 A107u (by decide))))
private theorem A121u:Affine.GradeRegion 12 6 2 28878890262550010000000025 1572852 1805000 0 0 :=
  A120u
private theorem A122u:Affine.GradeRegion 12 6 2 28878890262550010000000025 1572852 1805000 1 1 :=
  (zzJ (zzR 1572852 1629000 1 1 A109u (by decide)) (zzJ (zzR 1629000 1700000 1 1 A111u (by decide)) (zzR 1700000 1805000 1 1 A113u (by decide))))
private theorem A123u:Affine.GradeRegion 12 6 2 28878890262550010000000025 1572852 1805000 1 1 :=
  A122u
private theorem A124u:Affine.GradeRegion 12 6 2 28878890262550010000000025 1572852 1805000 2 2 :=
  (zzJ (zzR 1572852 1629000 2 2 A115u (by decide)) (zzJ (zzR 1629000 1700000 2 2 A117u (by decide)) (zzR 1700000 1805000 2 2 A119u (by decide))))
private theorem A125u:Affine.GradeRegion 12 6 2 28878890262550010000000025 1572852 1805000 2 2 :=
  A124u
theorem grade_a12_2_28878890262550010000000025:Affine.GradeRegion 12 6 2 28878890262550010000000025 1572852 1805000 0 2 :=
  (zzS A121u (zzS A123u A125u))
private theorem A126u:A28u.span 28987690261910010000000025 1572852 1629000 0 0 :=
  agree (xs:=qp5541) (by decide +kernel)
private theorem A127u:Affine.GradeRegion 12 6 2 28987690261910010000000025 1572852 1629000 0 0:=A28u.zone A29u (by decide) A126u
private theorem A128u:A26u.span 28987690261910010000000025 1629000 1700000 0 0 :=
  agree (xs:=qp5542) (by decide +kernel)
private theorem A129u:Affine.GradeRegion 12 6 2 28987690261910010000000025 1629000 1700000 0 0:=A26u.zone A27u (by decide) A128u
private theorem A130u:A18u.span 28987690261910010000000025 1700000 1805000 0 0 :=
  agree (xs:=qp5543) (by decide +kernel)
private theorem A131u:Affine.GradeRegion 12 6 2 28987690261910010000000025 1700000 1805000 0 0:=A18u.zone A19u (by decide) A130u
private theorem A132u:A28u.span 28987690261910010000000025 1572852 1629000 1 1 :=
  agree (xs:=qp5544) (by decide +kernel)
private theorem A133u:Affine.GradeRegion 12 6 2 28987690261910010000000025 1572852 1629000 1 1:=A28u.zone A29u (by decide) A132u
private theorem A134u:A26u.span 28987690261910010000000025 1629000 1700000 1 1 :=
  agree (xs:=qp5545) (by decide +kernel)
private theorem A135u:Affine.GradeRegion 12 6 2 28987690261910010000000025 1629000 1700000 1 1:=A26u.zone A27u (by decide) A134u
private theorem A136u:A18u.span 28987690261910010000000025 1700000 1805000 1 1 :=
  agree (xs:=qp5546) (by decide +kernel)
private theorem A137u:Affine.GradeRegion 12 6 2 28987690261910010000000025 1700000 1805000 1 1:=A18u.zone A19u (by decide) A136u
private theorem A138u:A28u.span 28987690261910010000000025 1572852 1629000 2 2 :=
  agree (xs:=qp5547) (by decide +kernel)
private theorem A139u:Affine.GradeRegion 12 6 2 28987690261910010000000025 1572852 1629000 2 2:=A28u.zone A29u (by decide) A138u
private theorem A140u:A26u.span 28987690261910010000000025 1629000 1700000 2 2 :=
  agree (xs:=qp5548) (by decide +kernel)
private theorem A141u:Affine.GradeRegion 12 6 2 28987690261910010000000025 1629000 1700000 2 2:=A26u.zone A27u (by decide) A140u
private theorem A142u:A18u.span 28987690261910010000000025 1700000 1805000 2 2 :=
  agree (xs:=qp5549) (by decide +kernel)
private theorem A143u:Affine.GradeRegion 12 6 2 28987690261910010000000025 1700000 1805000 2 2:=A18u.zone A19u (by decide) A142u
private theorem A144u:Affine.GradeRegion 12 6 2 28987690261910010000000025 1572852 1805000 0 0 :=
  (zzJ (zzR 1572852 1629000 0 0 A127u (by decide)) (zzJ (zzR 1629000 1700000 0 0 A129u (by decide)) (zzR 1700000 1805000 0 0 A131u (by decide))))
private theorem A145u:Affine.GradeRegion 12 6 2 28987690261910010000000025 1572852 1805000 0 0 :=
  A144u
private theorem A146u:Affine.GradeRegion 12 6 2 28987690261910010000000025 1572852 1805000 1 1 :=
  (zzJ (zzR 1572852 1629000 1 1 A133u (by decide)) (zzJ (zzR 1629000 1700000 1 1 A135u (by decide)) (zzR 1700000 1805000 1 1 A137u (by decide))))
private theorem A147u:Affine.GradeRegion 12 6 2 28987690261910010000000025 1572852 1805000 1 1 :=
  A146u
private theorem A148u:Affine.GradeRegion 12 6 2 28987690261910010000000025 1572852 1805000 2 2 :=
  (zzJ (zzR 1572852 1629000 2 2 A139u (by decide)) (zzJ (zzR 1629000 1700000 2 2 A141u (by decide)) (zzR 1700000 1805000 2 2 A143u (by decide))))
private theorem A149u:Affine.GradeRegion 12 6 2 28987690261910010000000025 1572852 1805000 2 2 :=
  A148u
theorem grade_a12_2_28987690261910010000000025:Affine.GradeRegion 12 6 2 28987690261910010000000025 1572852 1805000 0 2 :=
  (zzS A145u (zzS A147u A149u))
private theorem A150u:A28u.span 29054890260950010000000025 1572852 1629000 0 0 :=
  agree (xs:=qp5550) (by decide +kernel)
private theorem A151u:Affine.GradeRegion 12 6 2 29054890260950010000000025 1572852 1629000 0 0:=A28u.zone A29u (by decide) A150u
private theorem A152u:A26u.span 29054890260950010000000025 1629000 1700000 0 0 :=
  agree (xs:=qp5551) (by decide +kernel)
private theorem A153u:Affine.GradeRegion 12 6 2 29054890260950010000000025 1629000 1700000 0 0:=A26u.zone A27u (by decide) A152u
private theorem A154u:A18u.span 29054890260950010000000025 1700000 1805000 0 0 :=
  agree (xs:=qp5552) (by decide +kernel)
private theorem A155u:Affine.GradeRegion 12 6 2 29054890260950010000000025 1700000 1805000 0 0:=A18u.zone A19u (by decide) A154u
private theorem A156u:A28u.span 29054890260950010000000025 1572852 1629000 1 1 :=
  agree (xs:=qp5553) (by decide +kernel)
private theorem A157u:Affine.GradeRegion 12 6 2 29054890260950010000000025 1572852 1629000 1 1:=A28u.zone A29u (by decide) A156u
private theorem A158u:A26u.span 29054890260950010000000025 1629000 1700000 1 1 :=
  agree (xs:=qp5554) (by decide +kernel)
private theorem A159u:Affine.GradeRegion 12 6 2 29054890260950010000000025 1629000 1700000 1 1:=A26u.zone A27u (by decide) A158u
private theorem A160u:A18u.span 29054890260950010000000025 1700000 1805000 1 1 :=
  agree (xs:=qp5555) (by decide +kernel)
private theorem A161u:Affine.GradeRegion 12 6 2 29054890260950010000000025 1700000 1805000 1 1:=A18u.zone A19u (by decide) A160u
private theorem A162u:A28u.span 29054890260950010000000025 1572852 1629000 2 2 :=
  agree (xs:=qp5556) (by decide +kernel)
private theorem A163u:Affine.GradeRegion 12 6 2 29054890260950010000000025 1572852 1629000 2 2:=A28u.zone A29u (by decide) A162u
private theorem A164u:A26u.span 29054890260950010000000025 1629000 1700000 2 2 :=
  agree (xs:=qp5557) (by decide +kernel)
private theorem A165u:Affine.GradeRegion 12 6 2 29054890260950010000000025 1629000 1700000 2 2:=A26u.zone A27u (by decide) A164u
private theorem A166u:A18u.span 29054890260950010000000025 1700000 1805000 2 2 :=
  agree (xs:=qp5558) (by decide +kernel)
private theorem A167u:Affine.GradeRegion 12 6 2 29054890260950010000000025 1700000 1805000 2 2:=A18u.zone A19u (by decide) A166u
private theorem A168u:Affine.GradeRegion 12 6 2 29054890260950010000000025 1572852 1805000 0 0 :=
  (zzJ (zzR 1572852 1629000 0 0 A151u (by decide)) (zzJ (zzR 1629000 1700000 0 0 A153u (by decide)) (zzR 1700000 1805000 0 0 A155u (by decide))))
private theorem A169u:Affine.GradeRegion 12 6 2 29054890260950010000000025 1572852 1805000 0 0 :=
  A168u
private theorem A170u:Affine.GradeRegion 12 6 2 29054890260950010000000025 1572852 1805000 1 1 :=
  (zzJ (zzR 1572852 1629000 1 1 A157u (by decide)) (zzJ (zzR 1629000 1700000 1 1 A159u (by decide)) (zzR 1700000 1805000 1 1 A161u (by decide))))
private theorem A171u:Affine.GradeRegion 12 6 2 29054890260950010000000025 1572852 1805000 1 1 :=
  A170u
private theorem A172u:Affine.GradeRegion 12 6 2 29054890260950010000000025 1572852 1805000 2 2 :=
  (zzJ (zzR 1572852 1629000 2 2 A163u (by decide)) (zzJ (zzR 1629000 1700000 2 2 A165u (by decide)) (zzR 1700000 1805000 2 2 A167u (by decide))))
private theorem A173u:Affine.GradeRegion 12 6 2 29054890260950010000000025 1572852 1805000 2 2 :=
  A172u
theorem grade_a12_2_29054890260950010000000025:Affine.GradeRegion 12 6 2 29054890260950010000000025 1572852 1805000 0 2 :=
  (zzS A169u (zzS A171u A173u))
private theorem A174u:A28u.span 29094890260295610000000025 1572852 1629000 0 0 :=
  agree (xs:=qp5559) (by decide +kernel)
private theorem A175u:Affine.GradeRegion 12 6 2 29094890260295610000000025 1572852 1629000 0 0:=A28u.zone A29u (by decide) A174u
private theorem A176u:A26u.span 29094890260295610000000025 1629000 1700000 0 0 :=
  agree (xs:=qp5560) (by decide +kernel)
private theorem A177u:Affine.GradeRegion 12 6 2 29094890260295610000000025 1629000 1700000 0 0:=A26u.zone A27u (by decide) A176u
private theorem A178u:A18u.span 29094890260295610000000025 1700000 1805000 0 0 :=
  agree (xs:=qp5561) (by decide +kernel)
private theorem A179u:Affine.GradeRegion 12 6 2 29094890260295610000000025 1700000 1805000 0 0:=A18u.zone A19u (by decide) A178u
private theorem A180u:A28u.span 29094890260295610000000025 1572852 1629000 1 1 :=
  agree (xs:=qp5562) (by decide +kernel)
private theorem A181u:Affine.GradeRegion 12 6 2 29094890260295610000000025 1572852 1629000 1 1:=A28u.zone A29u (by decide) A180u
private theorem A182u:A26u.span 29094890260295610000000025 1629000 1700000 1 1 :=
  agree (xs:=qp5563) (by decide +kernel)
private theorem A183u:Affine.GradeRegion 12 6 2 29094890260295610000000025 1629000 1700000 1 1:=A26u.zone A27u (by decide) A182u
private theorem A184u:A18u.span 29094890260295610000000025 1700000 1805000 1 1 :=
  agree (xs:=qp5564) (by decide +kernel)
private theorem A185u:Affine.GradeRegion 12 6 2 29094890260295610000000025 1700000 1805000 1 1:=A18u.zone A19u (by decide) A184u
private theorem A186u:A28u.span 29094890260295610000000025 1572852 1629000 2 2 :=
  agree (xs:=qp5565) (by decide +kernel)
private theorem A187u:Affine.GradeRegion 12 6 2 29094890260295610000000025 1572852 1629000 2 2:=A28u.zone A29u (by decide) A186u
private theorem A188u:A26u.span 29094890260295610000000025 1629000 1700000 2 2 :=
  agree (xs:=qp5566) (by decide +kernel)
private theorem A189u:Affine.GradeRegion 12 6 2 29094890260295610000000025 1629000 1700000 2 2:=A26u.zone A27u (by decide) A188u
private theorem A190u:A18u.span 29094890260295610000000025 1700000 1805000 2 2 :=
  agree (xs:=qp5567) (by decide +kernel)
private theorem A191u:Affine.GradeRegion 12 6 2 29094890260295610000000025 1700000 1805000 2 2:=A18u.zone A19u (by decide) A190u
private theorem A192u:Affine.GradeRegion 12 6 2 29094890260295610000000025 1572852 1805000 0 0 :=
  (zzJ (zzR 1572852 1629000 0 0 A175u (by decide)) (zzJ (zzR 1629000 1700000 0 0 A177u (by decide)) (zzR 1700000 1805000 0 0 A179u (by decide))))
private theorem A193u:Affine.GradeRegion 12 6 2 29094890260295610000000025 1572852 1805000 0 0 :=
  A192u
private theorem A194u:Affine.GradeRegion 12 6 2 29094890260295610000000025 1572852 1805000 1 1 :=
  (zzJ (zzR 1572852 1629000 1 1 A181u (by decide)) (zzJ (zzR 1629000 1700000 1 1 A183u (by decide)) (zzR 1700000 1805000 1 1 A185u (by decide))))
private theorem A195u:Affine.GradeRegion 12 6 2 29094890260295610000000025 1572852 1805000 1 1 :=
  A194u
private theorem A196u:Affine.GradeRegion 12 6 2 29094890260295610000000025 1572852 1805000 2 2 :=
  (zzJ (zzR 1572852 1629000 2 2 A187u (by decide)) (zzJ (zzR 1629000 1700000 2 2 A189u (by decide)) (zzR 1700000 1805000 2 2 A191u (by decide))))
private theorem A197u:Affine.GradeRegion 12 6 2 29094890260295610000000025 1572852 1805000 2 2 :=
  A196u
theorem grade_a12_2_29094890260295610000000025:Affine.GradeRegion 12 6 2 29094890260295610000000025 1572852 1805000 0 2 :=
  (zzS A193u (zzS A195u A197u))
private theorem A198u:A28u.span 29374890000000000000000025 1572852 1629000 0 0 :=
  agree (xs:=[⟨1100054,18544,1590697,48586538944582015829334,147940,910,210496943632932344629,205003832279166249488,3048400993739421,0,8029925811532086⟩,⟨1100854,18549,1597948,48674371390543277917868,146421,910,210381908865487559901,199072493882166109688,15369964094508353,0,8025960610701471⟩,⟨1101865,18557,1606956,48781848948899214091734,146804,10,210206502163767370144,191683208859388760485,0,0,8018741690207191⟩,⟨1103085,18566,1617873,48912147496893849429103,147515,10,210181776676525057722,182907631560843016979,0,0,8017798487721446⟩,⟨1110287,19209,1628999,49050080510121971647716,146508,10,72114002943677062592,59695475588916268385,0,0,2750930898425181⟩]) (by decide +kernel)
private theorem A199u:Affine.GradeRegion 12 6 2 29374890000000000000000025 1572852 1629000 0 0:=A28u.zone A29u (by decide) A198u
private theorem A200u:A26u.span 29374890000000000000000025 1629000 1700000 0 0 :=
  agree (xs:=qp5569) (by decide +kernel)
private theorem A201u:Affine.GradeRegion 12 6 2 29374890000000000000000025 1629000 1700000 0 0:=A26u.zone A27u (by decide) A200u
private theorem A202u:A18u.span 29374890000000000000000025 1700000 1805000 0 0 :=
  agree (xs:=qp5570) (by decide +kernel)
private theorem A203u:Affine.GradeRegion 12 6 2 29374890000000000000000025 1700000 1805000 0 0:=A18u.zone A19u (by decide) A202u
private theorem A204u:A28u.span 29374890000000000000000025 1572852 1629000 1 1 :=
  agree (xs:=[⟨1099932,18535,1588603,48584240892161377986713,151951,910,210396306058129561758,206586428171173373107,1497601524394966,0,8026033550243436⟩,⟨1100423,18539,1593241,48637149418276316563152,151265,910,210177052698954052901,202654300317796304793,90991114599234012,0,8020742214282737⟩,⟨1100905,18542,1599065,48691120967843396912441,150471,10,210161096539045801745,197968026633717632499,0,0,8017009603082497⟩,⟨1101701,18547,1606276,48777572618130134294674,150211,10,210241262480238975884,192260270716906769770,0,0,8020067691049156⟩,⟨1102688,18555,1615041,48882421275708587043972,150596,10,210007765778028415663,185024961762724551594,0,0,8011160498734605⟩,⟨1109931,19199,1626571,49024633944010499392406,150488,10,71914893656247847166,60196736145388827727,0,0,2743335481882014⟩,⟨1104253,18567,1628999,49049480975431043055866,151331,10,209800091262538052153,173671072403190688534,0,0,8003238344670794⟩]) (by decide +kernel)
private theorem A205u:Affine.GradeRegion 12 6 2 29374890000000000000000025 1572852 1629000 1 1:=A28u.zone A29u (by decide) A204u
private theorem A206u:A26u.span 29374890000000000000000025 1629000 1700000 1 1 :=
  agree (xs:=qp5572) (by decide +kernel)
private theorem A207u:Affine.GradeRegion 12 6 2 29374890000000000000000025 1629000 1700000 1 1:=A26u.zone A27u (by decide) A206u
private theorem A208u:A18u.span 29374890000000000000000025 1700000 1805000 1 1 :=
  agree (xs:=qp5573) (by decide +kernel)
private theorem A209u:Affine.GradeRegion 12 6 2 29374890000000000000000025 1700000 1805000 1 1:=A18u.zone A19u (by decide) A208u
private theorem A210u:A28u.span 29374890000000000000000025 1572852 1629000 2 2 :=
  agree (xs:=[⟨1100173,18530,1586851,48615212240109237043090,160039,10,209916697299020040419,207518395188689210718,0,0,8007686511956026⟩,⟨1100173,18530,1589269,48617148498707828010107,160039,10,209916697299020040419,205582136590098243701,0,0,8007686511956026⟩,⟨1100172,18530,1592320,48619483794808710399552,160040,910,209915238546212144118,203137595743467317893,690913540267830,0,8007654585586487⟩,⟨1100598,18532,1596097,48668273942866342256967,156954,910,209903554842575787280,200102505912420798162,62853919008663782,0,8009343085086197⟩,⟨1101021,18535,1600796,48714773703033910309430,156482,10,209846687400711983271,196286190557114338478,0,0,8005015846279602⟩,⟨1101659,18539,1606583,48784100670613862689885,156250,10,209916894758880358006,191717808504054484072,0,0,8007694044451918⟩,⟨1102442,18545,1613577,48868462138938500194681,155387,10,209705126947347498786,185929468995984450188,0,0,7999615743535901⟩,⟨1103385,18553,1621922,48967269043280572880104,157402,10,209493996853814595986,179073317821537273557,0,0,7991561769630989⟩,⟨1104168,18558,1628999,49052778027986463969777,156616,10,209515275427869099762,173435303814403619832,0,0,7992373482813611⟩]) (by decide +kernel)
private theorem A211u:Affine.GradeRegion 12 6 2 29374890000000000000000025 1572852 1629000 2 2:=A28u.zone A29u (by decide) A210u
private theorem A212u:A26u.span 29374890000000000000000025 1629000 1700000 2 2 :=
  agree (xs:=qp5575) (by decide +kernel)
private theorem A213u:Affine.GradeRegion 12 6 2 29374890000000000000000025 1629000 1700000 2 2:=A26u.zone A27u (by decide) A212u
private theorem A214u:A18u.span 29374890000000000000000025 1700000 1805000 2 2 :=
  agree (xs:=qp5576) (by decide +kernel)
private theorem A215u:Affine.GradeRegion 12 6 2 29374890000000000000000025 1700000 1805000 2 2:=A18u.zone A19u (by decide) A214u
private theorem A216u:Affine.GradeRegion 12 6 2 29374890000000000000000025 1572852 1805000 0 0 :=
  (zzJ (zzR 1572852 1629000 0 0 A199u (by decide)) (zzJ (zzR 1629000 1700000 0 0 A201u (by decide)) (zzR 1700000 1805000 0 0 A203u (by decide))))
private theorem A217u:Affine.GradeRegion 12 6 2 29374890000000000000000025 1572852 1805000 0 0 :=
  A216u
private theorem A218u:Affine.GradeRegion 12 6 2 29374890000000000000000025 1572852 1805000 1 1 :=
  (zzJ (zzR 1572852 1629000 1 1 A205u (by decide)) (zzJ (zzR 1629000 1700000 1 1 A207u (by decide)) (zzR 1700000 1805000 1 1 A209u (by decide))))
private theorem A219u:Affine.GradeRegion 12 6 2 29374890000000000000000025 1572852 1805000 1 1 :=
  A218u
private theorem A220u:Affine.GradeRegion 12 6 2 29374890000000000000000025 1572852 1805000 2 2 :=
  (zzJ (zzR 1572852 1629000 2 2 A211u (by decide)) (zzJ (zzR 1629000 1700000 2 2 A213u (by decide)) (zzR 1700000 1805000 2 2 A215u (by decide))))
private theorem A221u:Affine.GradeRegion 12 6 2 29374890000000000000000025 1572852 1805000 2 2 :=
  A220u
theorem grade_a12_2_29374890000000000000000025:Affine.GradeRegion 12 6 2 29374890000000000000000025 1572852 1805000 0 2 :=
  (zzS A217u (zzS A219u A221u))
end Aster71.Bevel.Tilt
end

section
set_option maxHeartbeats 8500000
set_option maxRecDepth 42000
namespace Aster71.Bevel.Tilt
open Swell
private def B0u:List Node:=qp5667
private def B1u:List Node:=qp5668
private def B2u:List Node:=qp5669
private def B3u:List Node:=qp5670
private def B4u:List Node:=qp5671
private def B5u:List Node:=qp5672
private def B6u:List Node:=qp5673
private def B7u:List Node:=qp5674
private def B8u:List Node:=qp5675
private def B9u:List Node:=qp5676
private def B10u:List Node:=qp5677
private def B11u:List Node:=qp5678
private def B12u:List Node:=qp5679
private def B13u:List Node:=qp5680
private def B14u:List Node:=qp5681
private def B15u:List Node:=qp5682
private def B16u:List Node:=qp5683
private def B17u:List Node:=qp5684
private def B18u:List Node:=qp5685
private def B19u:List Node:=qp5686
private def B20u:Deck:=⟨12,3,25,1497980,628579,112408,258162,17999999,23851,73346552982671588107213607⟩
private theorem B21u:B20u.good:=B20u.pair [6,337225,516325] 78278258 B0u 121822350 B1u (by decide) (by decide +kernel) (by decide +kernel)
private def B22u:Deck:=⟨12,3,25,1368687,555089,94256,250482,17999999,21214,46465531023379574127376280⟩
private theorem B23u:B22u.good:=B22u.pair [6,282769,500965] 73724710 B2u 115041797 B3u (by decide) (by decide +kernel) (by decide +kernel)
private def B24u:Deck:=⟨12,3,25,1513668,652571,114137,290673,17999999,24118,83102763807056379891471732⟩
private theorem B25u:B24u.good:=B24u.pair [6,342412,581347] 79626997 B4u 123670369 B5u (by decide) (by decide +kernel) (by decide +kernel)
private def B26u:Deck:=⟨12,3,25,1466433,691518,135037,296264,10939473,23676,94873222102536453493165008⟩
private theorem B27u:B26u.good:=B26u.pair [6,405112,592529] 63540741 B6u 98020573 B7u (by decide) (by decide +kernel) (by decide +kernel)
private def B28u:Deck:=⟨12,3,25,998111,480568,86231,210965,5980421,15412,21261913085634965421340448⟩
private theorem B29u:B28u.good:=B28u.pair [6,258694,421931] 39112582 B8u 60242188 B9u (by decide) (by decide +kernel) (by decide +kernel)
private def B30u:Deck:=⟨12,3,25,1450419,581226,104160,238586,17999999,22177,56352806055841362069248965⟩
private theorem B31u:B30u.good:=B30u.pair [6,312481,477173] 75491688 B10u 117902533 B11u (by decide) (by decide +kernel) (by decide +kernel)
private def B32u:Deck:=⟨12,3,25,1426898,577957,100858,238600,17999999,21884,54387487869272117200132596⟩
private theorem B33u:B32u.good:=B32u.pair [6,302575,477201] 75229752 B12u 117397916 B13u (by decide) (by decide +kernel) (by decide +kernel)
private def B34u:Deck:=⟨12,3,25,1348691,549305,96317,226559,17221938,20814,44191755802553725421511896⟩
private theorem B35u:B34u.good:=B34u.pair [6,288952,453119] 71714976 B14u 111866654 B15u (by decide) (by decide +kernel) (by decide +kernel)
private def B36u:Deck:=⟨12,3,25,1413609,566465,101015,232778,17999999,20860,50912740183325343629549406⟩
private theorem B37u:B36u.good:=B36u.pair [6,303046,465557] 74529622 B16u 116402532 B17u (by decide) (by decide +kernel) (by decide +kernel)
private def B38u:Deck:=⟨12,3,25,1516939,614211,110721,251801,17999999,22653,69355887799557720504732797⟩
private theorem B39u:B38u.good:=B38u.pair [6,332164,503603] 77548719 B18u 121014189 B19u (by decide) (by decide +kernel) (by decide +kernel)
private theorem B40u:B20u.span 25 1805000 1870000 0 0 :=
  agree (xs:=qp5577) (by decide +kernel)
private theorem B41u:Affine.GradeRegion 12 6 3 25 1805000 1870000 0 0:=B20u.zone B21u (by decide) B40u
private theorem B42u:B22u.span 25 1870000 1900000 0 0 :=
  agree (xs:=qp5578) (by decide +kernel)
private theorem B43u:Affine.GradeRegion 12 6 3 25 1870000 1900000 0 0:=B22u.zone B23u (by decide) B42u
private theorem B44u:B20u.span 25 1805000 1870000 1 1 :=
  agree (xs:=qp5579) (by decide +kernel)
private theorem B45u:Affine.GradeRegion 12 6 3 25 1805000 1870000 1 1:=B20u.zone B21u (by decide) B44u
private theorem B46u:B22u.span 25 1870000 1900000 1 1 :=
  agree (xs:=qp5580) (by decide +kernel)
private theorem B47u:Affine.GradeRegion 12 6 3 25 1870000 1900000 1 1:=B22u.zone B23u (by decide) B46u
private theorem B48u:B20u.span 25 1805000 1870000 2 2 :=
  agree (xs:=qp5581) (by decide +kernel)
private theorem B49u:Affine.GradeRegion 12 6 3 25 1805000 1870000 2 2:=B20u.zone B21u (by decide) B48u
private theorem B50u:B22u.span 25 1870000 1900000 2 2 :=
  agree (xs:=qp5582) (by decide +kernel)
private theorem B51u:Affine.GradeRegion 12 6 3 25 1870000 1900000 2 2:=B22u.zone B23u (by decide) B50u
private theorem B52u:B24u.span 25 1900000 2280000 0 6 :=
  agree (xs:=qp5583) (by decide +kernel)
private theorem B53u:Affine.GradeRegion 12 6 3 25 1900000 2280000 0 6:=B24u.zone B25u (by decide) B52u
private theorem B54u:B26u.span 25 2280000 2600000 0 6 :=
  agree (xs:=qp5584) (by decide +kernel)
private theorem B55u:Affine.GradeRegion 12 6 3 25 2280000 2600000 0 6:=B26u.zone B27u (by decide) B54u
private theorem B56u:B28u.span 25 2600000 3210193 0 6 :=
  agree (xs:=qp5585) (by decide +kernel)
private theorem B57u:Affine.GradeRegion 12 6 3 25 2600000 3210193 0 6:=B28u.zone B29u (by decide) B56u
private theorem B58u:Affine.GradeRegion 12 6 3 25 1805000 3210193 0 0 :=
  (zzJ (zzR 1805000 1870000 0 0 B41u (by decide)) (zzJ (zzR 1870000 1900000 0 0 B43u (by decide)) (zzJ (zzR 1900000 2280000 0 0 B53u (by decide)) (zzJ (zzR 2280000 2600000 0 0 B55u (by decide)) (zzR 2600000 3210193 0 0 B57u (by decide))))))
private theorem B59u:Affine.GradeRegion 12 6 3 25 1805000 3210193 0 0 :=
  B58u
private theorem B60u:Affine.GradeRegion 12 6 3 25 1805000 3210193 1 1 :=
  (zzJ (zzR 1805000 1870000 1 1 B45u (by decide)) (zzJ (zzR 1870000 1900000 1 1 B47u (by decide)) (zzJ (zzR 1900000 2280000 1 1 B53u (by decide)) (zzJ (zzR 2280000 2600000 1 1 B55u (by decide)) (zzR 2600000 3210193 1 1 B57u (by decide))))))
private theorem B61u:Affine.GradeRegion 12 6 3 25 1805000 3210193 1 1 :=
  B60u
private theorem B62u:Affine.GradeRegion 12 6 3 25 1805000 3210193 2 2 :=
  (zzJ (zzR 1805000 1870000 2 2 B49u (by decide)) (zzJ (zzR 1870000 1900000 2 2 B51u (by decide)) (zzJ (zzR 1900000 2280000 2 2 B53u (by decide)) (zzJ (zzR 2280000 2600000 2 2 B55u (by decide)) (zzR 2600000 3210193 2 2 B57u (by decide))))))
private theorem B63u:Affine.GradeRegion 12 6 3 25 1805000 3210193 2 2 :=
  B62u
theorem grade_a12_3_25:Affine.GradeRegion 12 6 3 25 1805000 3210193 0 2 :=
  (zzS B59u (zzS B61u B63u))
private theorem B64u:B30u.span 28526890265750010000000025 1572852 1629000 0 0 :=
  agree (xs:=qp5586) (by decide +kernel)
private theorem B65u:Affine.GradeRegion 12 6 3 28526890265750010000000025 1572852 1629000 0 0:=B30u.zone B31u (by decide) B64u
private theorem B66u:B32u.span 28526890265750010000000025 1629000 1700000 0 0 :=
  agree (xs:=qp5587) (by decide +kernel)
private theorem B67u:Affine.GradeRegion 12 6 3 28526890265750010000000025 1629000 1700000 0 0:=B32u.zone B33u (by decide) B66u
private theorem B68u:B34u.span 28526890265750010000000025 1700000 1805000 0 0 :=
  agree (xs:=qp5588) (by decide +kernel)
private theorem B69u:Affine.GradeRegion 12 6 3 28526890265750010000000025 1700000 1805000 0 0:=B34u.zone B35u (by decide) B68u
private theorem B70u:B30u.span 28526890265750010000000025 1572852 1629000 1 1 :=
  agree (xs:=qp5589) (by decide +kernel)
private theorem B71u:Affine.GradeRegion 12 6 3 28526890265750010000000025 1572852 1629000 1 1:=B30u.zone B31u (by decide) B70u
private theorem B72u:B32u.span 28526890265750010000000025 1629000 1700000 1 1 :=
  agree (xs:=qp5590) (by decide +kernel)
private theorem B73u:Affine.GradeRegion 12 6 3 28526890265750010000000025 1629000 1700000 1 1:=B32u.zone B33u (by decide) B72u
private theorem B74u:B34u.span 28526890265750010000000025 1700000 1805000 1 1 :=
  agree (xs:=qp5591) (by decide +kernel)
private theorem B75u:Affine.GradeRegion 12 6 3 28526890265750010000000025 1700000 1805000 1 1:=B34u.zone B35u (by decide) B74u
private theorem B76u:B30u.span 28526890265750010000000025 1572852 1629000 2 2 :=
  agree (xs:=qp5592) (by decide +kernel)
private theorem B77u:Affine.GradeRegion 12 6 3 28526890265750010000000025 1572852 1629000 2 2:=B30u.zone B31u (by decide) B76u
private theorem B78u:B32u.span 28526890265750010000000025 1629000 1700000 2 2 :=
  agree (xs:=qp5593) (by decide +kernel)
private theorem B79u:Affine.GradeRegion 12 6 3 28526890265750010000000025 1629000 1700000 2 2:=B32u.zone B33u (by decide) B78u
private theorem B80u:B34u.span 28526890265750010000000025 1700000 1805000 2 2 :=
  agree (xs:=qp5594) (by decide +kernel)
private theorem B81u:Affine.GradeRegion 12 6 3 28526890265750010000000025 1700000 1805000 2 2:=B34u.zone B35u (by decide) B80u
private theorem B82u:Affine.GradeRegion 12 6 3 28526890265750010000000025 1572852 1805000 0 0 :=
  (zzJ (zzR 1572852 1629000 0 0 B65u (by decide)) (zzJ (zzR 1629000 1700000 0 0 B67u (by decide)) (zzR 1700000 1805000 0 0 B69u (by decide))))
private theorem B83u:Affine.GradeRegion 12 6 3 28526890265750010000000025 1572852 1805000 0 0 :=
  B82u
private theorem B84u:Affine.GradeRegion 12 6 3 28526890265750010000000025 1572852 1805000 1 1 :=
  (zzJ (zzR 1572852 1629000 1 1 B71u (by decide)) (zzJ (zzR 1629000 1700000 1 1 B73u (by decide)) (zzR 1700000 1805000 1 1 B75u (by decide))))
private theorem B85u:Affine.GradeRegion 12 6 3 28526890265750010000000025 1572852 1805000 1 1 :=
  B84u
private theorem B86u:Affine.GradeRegion 12 6 3 28526890265750010000000025 1572852 1805000 2 2 :=
  (zzJ (zzR 1572852 1629000 2 2 B77u (by decide)) (zzJ (zzR 1629000 1700000 2 2 B79u (by decide)) (zzR 1700000 1805000 2 2 B81u (by decide))))
private theorem B87u:Affine.GradeRegion 12 6 3 28526890265750010000000025 1572852 1805000 2 2 :=
  B86u
theorem grade_a12_3_28526890265750010000000025:Affine.GradeRegion 12 6 3 28526890265750010000000025 1572852 1805000 0 2 :=
  (zzS B83u (zzS B85u B87u))
private theorem B88u:B30u.span 28535040267510010000000025 1572852 1629000 0 0 :=
  agree (xs:=qp5595) (by decide +kernel)
private theorem B89u:Affine.GradeRegion 12 6 3 28535040267510010000000025 1572852 1629000 0 0:=B30u.zone B31u (by decide) B88u
private theorem B90u:B32u.span 28535040267510010000000025 1629000 1700000 0 0 :=
  agree (xs:=qp5596) (by decide +kernel)
private theorem B91u:Affine.GradeRegion 12 6 3 28535040267510010000000025 1629000 1700000 0 0:=B32u.zone B33u (by decide) B90u
private theorem B92u:B34u.span 28535040267510010000000025 1700000 1805000 0 0 :=
  agree (xs:=qp5597) (by decide +kernel)
private theorem B93u:Affine.GradeRegion 12 6 3 28535040267510010000000025 1700000 1805000 0 0:=B34u.zone B35u (by decide) B92u
private theorem B94u:B30u.span 28535040267510010000000025 1572852 1629000 1 1 :=
  agree (xs:=qp5598) (by decide +kernel)
private theorem B95u:Affine.GradeRegion 12 6 3 28535040267510010000000025 1572852 1629000 1 1:=B30u.zone B31u (by decide) B94u
private theorem B96u:B32u.span 28535040267510010000000025 1629000 1700000 1 1 :=
  agree (xs:=qp5599) (by decide +kernel)
private theorem B97u:Affine.GradeRegion 12 6 3 28535040267510010000000025 1629000 1700000 1 1:=B32u.zone B33u (by decide) B96u
private theorem B98u:B34u.span 28535040267510010000000025 1700000 1805000 1 1 :=
  agree (xs:=qp5600) (by decide +kernel)
private theorem B99u:Affine.GradeRegion 12 6 3 28535040267510010000000025 1700000 1805000 1 1:=B34u.zone B35u (by decide) B98u
private theorem B100u:B30u.span 28535040267510010000000025 1572852 1629000 2 2 :=
  agree (xs:=qp5601) (by decide +kernel)
private theorem B101u:Affine.GradeRegion 12 6 3 28535040267510010000000025 1572852 1629000 2 2:=B30u.zone B31u (by decide) B100u
private theorem B102u:B32u.span 28535040267510010000000025 1629000 1700000 2 2 :=
  agree (xs:=qp5602) (by decide +kernel)
private theorem B103u:Affine.GradeRegion 12 6 3 28535040267510010000000025 1629000 1700000 2 2:=B32u.zone B33u (by decide) B102u
private theorem B104u:B34u.span 28535040267510010000000025 1700000 1805000 2 2 :=
  agree (xs:=qp5603) (by decide +kernel)
private theorem B105u:Affine.GradeRegion 12 6 3 28535040267510010000000025 1700000 1805000 2 2:=B34u.zone B35u (by decide) B104u
private theorem B106u:Affine.GradeRegion 12 6 3 28535040267510010000000025 1572852 1805000 0 0 :=
  (zzJ (zzR 1572852 1629000 0 0 B89u (by decide)) (zzJ (zzR 1629000 1700000 0 0 B91u (by decide)) (zzR 1700000 1805000 0 0 B93u (by decide))))
private theorem B107u:Affine.GradeRegion 12 6 3 28535040267510010000000025 1572852 1805000 0 0 :=
  B106u
private theorem B108u:Affine.GradeRegion 12 6 3 28535040267510010000000025 1572852 1805000 1 1 :=
  (zzJ (zzR 1572852 1629000 1 1 B95u (by decide)) (zzJ (zzR 1629000 1700000 1 1 B97u (by decide)) (zzR 1700000 1805000 1 1 B99u (by decide))))
private theorem B109u:Affine.GradeRegion 12 6 3 28535040267510010000000025 1572852 1805000 1 1 :=
  B108u
private theorem B110u:Affine.GradeRegion 12 6 3 28535040267510010000000025 1572852 1805000 2 2 :=
  (zzJ (zzR 1572852 1629000 2 2 B101u (by decide)) (zzJ (zzR 1629000 1700000 2 2 B103u (by decide)) (zzR 1700000 1805000 2 2 B105u (by decide))))
private theorem B111u:Affine.GradeRegion 12 6 3 28535040267510010000000025 1572852 1805000 2 2 :=
  B110u
theorem grade_a12_3_28535040267510010000000025:Affine.GradeRegion 12 6 3 28535040267510010000000025 1572852 1805000 0 2 :=
  (zzS B107u (zzS B109u B111u))
private theorem B112u:B30u.span 28878890262550010000000025 1572852 1629000 0 0 :=
  agree (xs:=qp5604) (by decide +kernel)
private theorem B113u:Affine.GradeRegion 12 6 3 28878890262550010000000025 1572852 1629000 0 0:=B30u.zone B31u (by decide) B112u
private theorem B114u:B32u.span 28878890262550010000000025 1629000 1700000 0 0 :=
  agree (xs:=qp5605) (by decide +kernel)
private theorem B115u:Affine.GradeRegion 12 6 3 28878890262550010000000025 1629000 1700000 0 0:=B32u.zone B33u (by decide) B114u
private theorem B116u:B34u.span 28878890262550010000000025 1700000 1805000 0 0 :=
  agree (xs:=qp5606) (by decide +kernel)
private theorem B117u:Affine.GradeRegion 12 6 3 28878890262550010000000025 1700000 1805000 0 0:=B34u.zone B35u (by decide) B116u
private theorem B118u:B30u.span 28878890262550010000000025 1572852 1629000 1 1 :=
  agree (xs:=qp5607) (by decide +kernel)
private theorem B119u:Affine.GradeRegion 12 6 3 28878890262550010000000025 1572852 1629000 1 1:=B30u.zone B31u (by decide) B118u
private theorem B120u:B32u.span 28878890262550010000000025 1629000 1700000 1 1 :=
  agree (xs:=qp5608) (by decide +kernel)
private theorem B121u:Affine.GradeRegion 12 6 3 28878890262550010000000025 1629000 1700000 1 1:=B32u.zone B33u (by decide) B120u
private theorem B122u:B34u.span 28878890262550010000000025 1700000 1805000 1 1 :=
  agree (xs:=qp5609) (by decide +kernel)
private theorem B123u:Affine.GradeRegion 12 6 3 28878890262550010000000025 1700000 1805000 1 1:=B34u.zone B35u (by decide) B122u
private theorem B124u:B30u.span 28878890262550010000000025 1572852 1629000 2 2 :=
  agree (xs:=qp5610) (by decide +kernel)
private theorem B125u:Affine.GradeRegion 12 6 3 28878890262550010000000025 1572852 1629000 2 2:=B30u.zone B31u (by decide) B124u
private theorem B126u:B32u.span 28878890262550010000000025 1629000 1700000 2 2 :=
  agree (xs:=qp5611) (by decide +kernel)
private theorem B127u:Affine.GradeRegion 12 6 3 28878890262550010000000025 1629000 1700000 2 2:=B32u.zone B33u (by decide) B126u
private theorem B128u:B34u.span 28878890262550010000000025 1700000 1805000 2 2 :=
  agree (xs:=qp5612) (by decide +kernel)
private theorem B129u:Affine.GradeRegion 12 6 3 28878890262550010000000025 1700000 1805000 2 2:=B34u.zone B35u (by decide) B128u
private theorem B130u:Affine.GradeRegion 12 6 3 28878890262550010000000025 1572852 1805000 0 0 :=
  (zzJ (zzR 1572852 1629000 0 0 B113u (by decide)) (zzJ (zzR 1629000 1700000 0 0 B115u (by decide)) (zzR 1700000 1805000 0 0 B117u (by decide))))
private theorem B131u:Affine.GradeRegion 12 6 3 28878890262550010000000025 1572852 1805000 0 0 :=
  B130u
private theorem B132u:Affine.GradeRegion 12 6 3 28878890262550010000000025 1572852 1805000 1 1 :=
  (zzJ (zzR 1572852 1629000 1 1 B119u (by decide)) (zzJ (zzR 1629000 1700000 1 1 B121u (by decide)) (zzR 1700000 1805000 1 1 B123u (by decide))))
private theorem B133u:Affine.GradeRegion 12 6 3 28878890262550010000000025 1572852 1805000 1 1 :=
  B132u
private theorem B134u:Affine.GradeRegion 12 6 3 28878890262550010000000025 1572852 1805000 2 2 :=
  (zzJ (zzR 1572852 1629000 2 2 B125u (by decide)) (zzJ (zzR 1629000 1700000 2 2 B127u (by decide)) (zzR 1700000 1805000 2 2 B129u (by decide))))
private theorem B135u:Affine.GradeRegion 12 6 3 28878890262550010000000025 1572852 1805000 2 2 :=
  B134u
theorem grade_a12_3_28878890262550010000000025:Affine.GradeRegion 12 6 3 28878890262550010000000025 1572852 1805000 0 2 :=
  (zzS B131u (zzS B133u B135u))
private theorem B136u:B30u.span 28987690261910010000000025 1572852 1629000 0 0 :=
  agree (xs:=qp5613) (by decide +kernel)
private theorem B137u:Affine.GradeRegion 12 6 3 28987690261910010000000025 1572852 1629000 0 0:=B30u.zone B31u (by decide) B136u
private theorem B138u:B32u.span 28987690261910010000000025 1629000 1700000 0 0 :=
  agree (xs:=qp5614) (by decide +kernel)
private theorem B139u:Affine.GradeRegion 12 6 3 28987690261910010000000025 1629000 1700000 0 0:=B32u.zone B33u (by decide) B138u
private theorem B140u:B34u.span 28987690261910010000000025 1700000 1805000 0 0 :=
  agree (xs:=qp5615) (by decide +kernel)
private theorem B141u:Affine.GradeRegion 12 6 3 28987690261910010000000025 1700000 1805000 0 0:=B34u.zone B35u (by decide) B140u
private theorem B142u:B30u.span 28987690261910010000000025 1572852 1629000 1 1 :=
  agree (xs:=qp5616) (by decide +kernel)
private theorem B143u:Affine.GradeRegion 12 6 3 28987690261910010000000025 1572852 1629000 1 1:=B30u.zone B31u (by decide) B142u
private theorem B144u:B32u.span 28987690261910010000000025 1629000 1700000 1 1 :=
  agree (xs:=qp5617) (by decide +kernel)
private theorem B145u:Affine.GradeRegion 12 6 3 28987690261910010000000025 1629000 1700000 1 1:=B32u.zone B33u (by decide) B144u
private theorem B146u:B34u.span 28987690261910010000000025 1700000 1805000 1 1 :=
  agree (xs:=qp5618) (by decide +kernel)
private theorem B147u:Affine.GradeRegion 12 6 3 28987690261910010000000025 1700000 1805000 1 1:=B34u.zone B35u (by decide) B146u
private theorem B148u:B30u.span 28987690261910010000000025 1572852 1629000 2 2 :=
  agree (xs:=qp5619) (by decide +kernel)
private theorem B149u:Affine.GradeRegion 12 6 3 28987690261910010000000025 1572852 1629000 2 2:=B30u.zone B31u (by decide) B148u
private theorem B150u:B32u.span 28987690261910010000000025 1629000 1700000 2 2 :=
  agree (xs:=qp5620) (by decide +kernel)
private theorem B151u:Affine.GradeRegion 12 6 3 28987690261910010000000025 1629000 1700000 2 2:=B32u.zone B33u (by decide) B150u
private theorem B152u:B34u.span 28987690261910010000000025 1700000 1805000 2 2 :=
  agree (xs:=qp5621) (by decide +kernel)
private theorem B153u:Affine.GradeRegion 12 6 3 28987690261910010000000025 1700000 1805000 2 2:=B34u.zone B35u (by decide) B152u
private theorem B154u:Affine.GradeRegion 12 6 3 28987690261910010000000025 1572852 1805000 0 0 :=
  (zzJ (zzR 1572852 1629000 0 0 B137u (by decide)) (zzJ (zzR 1629000 1700000 0 0 B139u (by decide)) (zzR 1700000 1805000 0 0 B141u (by decide))))
private theorem B155u:Affine.GradeRegion 12 6 3 28987690261910010000000025 1572852 1805000 0 0 :=
  B154u
private theorem B156u:Affine.GradeRegion 12 6 3 28987690261910010000000025 1572852 1805000 1 1 :=
  (zzJ (zzR 1572852 1629000 1 1 B143u (by decide)) (zzJ (zzR 1629000 1700000 1 1 B145u (by decide)) (zzR 1700000 1805000 1 1 B147u (by decide))))
private theorem B157u:Affine.GradeRegion 12 6 3 28987690261910010000000025 1572852 1805000 1 1 :=
  B156u
private theorem B158u:Affine.GradeRegion 12 6 3 28987690261910010000000025 1572852 1805000 2 2 :=
  (zzJ (zzR 1572852 1629000 2 2 B149u (by decide)) (zzJ (zzR 1629000 1700000 2 2 B151u (by decide)) (zzR 1700000 1805000 2 2 B153u (by decide))))
private theorem B159u:Affine.GradeRegion 12 6 3 28987690261910010000000025 1572852 1805000 2 2 :=
  B158u
theorem grade_a12_3_28987690261910010000000025:Affine.GradeRegion 12 6 3 28987690261910010000000025 1572852 1805000 0 2 :=
  (zzS B155u (zzS B157u B159u))
private theorem B160u:B30u.span 29054890260950010000000025 1572852 1629000 0 0 :=
  agree (xs:=qp5622) (by decide +kernel)
private theorem B161u:Affine.GradeRegion 12 6 3 29054890260950010000000025 1572852 1629000 0 0:=B30u.zone B31u (by decide) B160u
private theorem B162u:B32u.span 29054890260950010000000025 1629000 1700000 0 0 :=
  agree (xs:=qp5623) (by decide +kernel)
private theorem B163u:Affine.GradeRegion 12 6 3 29054890260950010000000025 1629000 1700000 0 0:=B32u.zone B33u (by decide) B162u
private theorem B164u:B34u.span 29054890260950010000000025 1700000 1805000 0 0 :=
  agree (xs:=qp5624) (by decide +kernel)
private theorem B165u:Affine.GradeRegion 12 6 3 29054890260950010000000025 1700000 1805000 0 0:=B34u.zone B35u (by decide) B164u
private theorem B166u:B30u.span 29054890260950010000000025 1572852 1629000 1 1 :=
  agree (xs:=qp5625) (by decide +kernel)
private theorem B167u:Affine.GradeRegion 12 6 3 29054890260950010000000025 1572852 1629000 1 1:=B30u.zone B31u (by decide) B166u
private theorem B168u:B32u.span 29054890260950010000000025 1629000 1700000 1 1 :=
  agree (xs:=qp5626) (by decide +kernel)
private theorem B169u:Affine.GradeRegion 12 6 3 29054890260950010000000025 1629000 1700000 1 1:=B32u.zone B33u (by decide) B168u
private theorem B170u:B34u.span 29054890260950010000000025 1700000 1805000 1 1 :=
  agree (xs:=qp5627) (by decide +kernel)
private theorem B171u:Affine.GradeRegion 12 6 3 29054890260950010000000025 1700000 1805000 1 1:=B34u.zone B35u (by decide) B170u
private theorem B172u:B30u.span 29054890260950010000000025 1572852 1629000 2 2 :=
  agree (xs:=qp5628) (by decide +kernel)
private theorem B173u:Affine.GradeRegion 12 6 3 29054890260950010000000025 1572852 1629000 2 2:=B30u.zone B31u (by decide) B172u
private theorem B174u:B32u.span 29054890260950010000000025 1629000 1700000 2 2 :=
  agree (xs:=qp5629) (by decide +kernel)
private theorem B175u:Affine.GradeRegion 12 6 3 29054890260950010000000025 1629000 1700000 2 2:=B32u.zone B33u (by decide) B174u
private theorem B176u:B34u.span 29054890260950010000000025 1700000 1805000 2 2 :=
  agree (xs:=qp5630) (by decide +kernel)
private theorem B177u:Affine.GradeRegion 12 6 3 29054890260950010000000025 1700000 1805000 2 2:=B34u.zone B35u (by decide) B176u
private theorem B178u:Affine.GradeRegion 12 6 3 29054890260950010000000025 1572852 1805000 0 0 :=
  (zzJ (zzR 1572852 1629000 0 0 B161u (by decide)) (zzJ (zzR 1629000 1700000 0 0 B163u (by decide)) (zzR 1700000 1805000 0 0 B165u (by decide))))
private theorem B179u:Affine.GradeRegion 12 6 3 29054890260950010000000025 1572852 1805000 0 0 :=
  B178u
private theorem B180u:Affine.GradeRegion 12 6 3 29054890260950010000000025 1572852 1805000 1 1 :=
  (zzJ (zzR 1572852 1629000 1 1 B167u (by decide)) (zzJ (zzR 1629000 1700000 1 1 B169u (by decide)) (zzR 1700000 1805000 1 1 B171u (by decide))))
private theorem B181u:Affine.GradeRegion 12 6 3 29054890260950010000000025 1572852 1805000 1 1 :=
  B180u
private theorem B182u:Affine.GradeRegion 12 6 3 29054890260950010000000025 1572852 1805000 2 2 :=
  (zzJ (zzR 1572852 1629000 2 2 B173u (by decide)) (zzJ (zzR 1629000 1700000 2 2 B175u (by decide)) (zzR 1700000 1805000 2 2 B177u (by decide))))
private theorem B183u:Affine.GradeRegion 12 6 3 29054890260950010000000025 1572852 1805000 2 2 :=
  B182u
theorem grade_a12_3_29054890260950010000000025:Affine.GradeRegion 12 6 3 29054890260950010000000025 1572852 1805000 0 2 :=
  (zzS B179u (zzS B181u B183u))
private theorem B184u:B30u.span 29094890260295610000000025 1572852 1629000 0 0 :=
  agree (xs:=qp5631) (by decide +kernel)
private theorem B185u:Affine.GradeRegion 12 6 3 29094890260295610000000025 1572852 1629000 0 0:=B30u.zone B31u (by decide) B184u
private theorem B186u:B32u.span 29094890260295610000000025 1629000 1700000 0 0 :=
  agree (xs:=qp5632) (by decide +kernel)
private theorem B187u:Affine.GradeRegion 12 6 3 29094890260295610000000025 1629000 1700000 0 0:=B32u.zone B33u (by decide) B186u
private theorem B188u:B34u.span 29094890260295610000000025 1700000 1805000 0 0 :=
  agree (xs:=qp5633) (by decide +kernel)
private theorem B189u:Affine.GradeRegion 12 6 3 29094890260295610000000025 1700000 1805000 0 0:=B34u.zone B35u (by decide) B188u
private theorem B190u:B30u.span 29094890260295610000000025 1572852 1629000 1 1 :=
  agree (xs:=qp5634) (by decide +kernel)
private theorem B191u:Affine.GradeRegion 12 6 3 29094890260295610000000025 1572852 1629000 1 1:=B30u.zone B31u (by decide) B190u
private theorem B192u:B32u.span 29094890260295610000000025 1629000 1700000 1 1 :=
  agree (xs:=qp5635) (by decide +kernel)
private theorem B193u:Affine.GradeRegion 12 6 3 29094890260295610000000025 1629000 1700000 1 1:=B32u.zone B33u (by decide) B192u
private theorem B194u:B34u.span 29094890260295610000000025 1700000 1805000 1 1 :=
  agree (xs:=qp5636) (by decide +kernel)
private theorem B195u:Affine.GradeRegion 12 6 3 29094890260295610000000025 1700000 1805000 1 1:=B34u.zone B35u (by decide) B194u
private theorem B196u:B30u.span 29094890260295610000000025 1572852 1629000 2 2 :=
  agree (xs:=qp5637) (by decide +kernel)
private theorem B197u:Affine.GradeRegion 12 6 3 29094890260295610000000025 1572852 1629000 2 2:=B30u.zone B31u (by decide) B196u
private theorem B198u:B32u.span 29094890260295610000000025 1629000 1700000 2 2 :=
  agree (xs:=qp5638) (by decide +kernel)
private theorem B199u:Affine.GradeRegion 12 6 3 29094890260295610000000025 1629000 1700000 2 2:=B32u.zone B33u (by decide) B198u
private theorem B200u:B34u.span 29094890260295610000000025 1700000 1805000 2 2 :=
  agree (xs:=qp5639) (by decide +kernel)
private theorem B201u:Affine.GradeRegion 12 6 3 29094890260295610000000025 1700000 1805000 2 2:=B34u.zone B35u (by decide) B200u
private theorem B202u:Affine.GradeRegion 12 6 3 29094890260295610000000025 1572852 1805000 0 0 :=
  (zzJ (zzR 1572852 1629000 0 0 B185u (by decide)) (zzJ (zzR 1629000 1700000 0 0 B187u (by decide)) (zzR 1700000 1805000 0 0 B189u (by decide))))
private theorem B203u:Affine.GradeRegion 12 6 3 29094890260295610000000025 1572852 1805000 0 0 :=
  B202u
private theorem B204u:Affine.GradeRegion 12 6 3 29094890260295610000000025 1572852 1805000 1 1 :=
  (zzJ (zzR 1572852 1629000 1 1 B191u (by decide)) (zzJ (zzR 1629000 1700000 1 1 B193u (by decide)) (zzR 1700000 1805000 1 1 B195u (by decide))))
private theorem B205u:Affine.GradeRegion 12 6 3 29094890260295610000000025 1572852 1805000 1 1 :=
  B204u
private theorem B206u:Affine.GradeRegion 12 6 3 29094890260295610000000025 1572852 1805000 2 2 :=
  (zzJ (zzR 1572852 1629000 2 2 B197u (by decide)) (zzJ (zzR 1629000 1700000 2 2 B199u (by decide)) (zzR 1700000 1805000 2 2 B201u (by decide))))
private theorem B207u:Affine.GradeRegion 12 6 3 29094890260295610000000025 1572852 1805000 2 2 :=
  B206u
theorem grade_a12_3_29094890260295610000000025:Affine.GradeRegion 12 6 3 29094890260295610000000025 1572852 1805000 0 2 :=
  (zzS B203u (zzS B205u B207u))
private theorem B208u:B36u.span 29374890000000000000000025 1572852 1629000 0 0 :=
  agree (xs:=qp5640) (by decide +kernel)
private theorem B209u:Affine.GradeRegion 12 6 3 29374890000000000000000025 1572852 1629000 0 0:=B36u.zone B37u (by decide) B208u
private theorem B210u:B38u.span 29374890000000000000000025 1629000 1700000 0 0 :=
  agree (xs:=qp5641) (by decide +kernel)
private theorem B211u:Affine.GradeRegion 12 6 3 29374890000000000000000025 1629000 1700000 0 0:=B38u.zone B39u (by decide) B210u
private theorem B212u:B34u.span 29374890000000000000000025 1700000 1805000 0 0 :=
  agree (xs:=qp5642) (by decide +kernel)
private theorem B213u:Affine.GradeRegion 12 6 3 29374890000000000000000025 1700000 1805000 0 0:=B34u.zone B35u (by decide) B212u
private theorem B214u:B36u.span 29374890000000000000000025 1572852 1629000 1 1 :=
  agree (xs:=[⟨1231088,20872,1590280,77358620453802779742982,172430,910,339856909065072259866,331530894341081816435,77319667523887674,0,12967166777261496⟩,⟨1231355,20873,1597027,77408483206176498224993,170711,910,339858516857155377209,322783129671493055001,49093496908584482,0,12966259040999341⟩,⟨1232411,20881,1605421,77568807601163201339956,171128,10,339723591911059709422,311776588510020575840,0,0,12959426571314229⟩,⟨1233699,20891,1615619,77764227505432990084011,171551,10,339457763627753120846,298326946420003477987,0,0,12949286027059675⟩,⟨1242146,21623,1628999,78028841562391656996033,169944,10,116432142015609000129,96381726263157534168,0,0,4441533737778054⟩]) (by decide +kernel)
private theorem B215u:Affine.GradeRegion 12 6 3 29374890000000000000000025 1572852 1629000 1 1:=B36u.zone B37u (by decide) B214u
private theorem B216u:B38u.span 29374890000000000000000025 1629000 1700000 1 1 :=
  agree (xs:=qp5644) (by decide +kernel)
private theorem B217u:Affine.GradeRegion 12 6 3 29374890000000000000000025 1629000 1700000 1 1:=B38u.zone B39u (by decide) B216u
private theorem B218u:B34u.span 29374890000000000000000025 1700000 1805000 1 1 :=
  agree (xs:=qp5645) (by decide +kernel)
private theorem B219u:Affine.GradeRegion 12 6 3 29374890000000000000000025 1700000 1805000 1 1:=B34u.zone B35u (by decide) B218u
private theorem B220u:B36u.span 29374890000000000000000025 1572852 1629000 2 2 :=
  agree (xs:=[⟨1230732,20860,1588535,77320775545574635600460,182384,910,339731307713005092237,333667465327571847584,293720367680159,0,12959730989888612⟩,⟨1230772,20860,1593071,77333608747005036299817,181512,910,339732769776720694347,327790340575779055099,247510053933937,0,12959785176687975⟩,⟨1231480,20865,1598718,77444426916936887056829,178909,10,339438319098982918000,320194192594279075351,0,0,12948544277152364⟩,⟨1232350,20871,1605688,77578053895462673018942,178657,10,339428704564862045471,311160243421139251217,0,0,12948177511782153⟩,⟨1233412,20879,1614130,77739566851687731885597,179071,10,339265202969207569704,300084772539024960278,0,0,12941940420883468⟩,⟨1241431,21608,1624262,77942512047982700262829,177553,10,116420811738066741121,98476096928312084360,0,0,4441101521990462⟩,⟨1235275,20892,1628999,78027144857542399221445,177387,10,339052713282678967330,280665503826349710806,0,0,12933834582621726⟩]) (by decide +kernel)
private theorem B221u:Affine.GradeRegion 12 6 3 29374890000000000000000025 1572852 1629000 2 2:=B36u.zone B37u (by decide) B220u
private theorem B222u:B38u.span 29374890000000000000000025 1629000 1700000 2 2 :=
  agree (xs:=qp5647) (by decide +kernel)
private theorem B223u:Affine.GradeRegion 12 6 3 29374890000000000000000025 1629000 1700000 2 2:=B38u.zone B39u (by decide) B222u
private theorem B224u:B34u.span 29374890000000000000000025 1700000 1805000 2 2 :=
  agree (xs:=qp5648) (by decide +kernel)
private theorem B225u:Affine.GradeRegion 12 6 3 29374890000000000000000025 1700000 1805000 2 2:=B34u.zone B35u (by decide) B224u
private theorem B226u:Affine.GradeRegion 12 6 3 29374890000000000000000025 1572852 1805000 0 0 :=
  (zzJ (zzR 1572852 1629000 0 0 B209u (by decide)) (zzJ (zzR 1629000 1700000 0 0 B211u (by decide)) (zzR 1700000 1805000 0 0 B213u (by decide))))
private theorem B227u:Affine.GradeRegion 12 6 3 29374890000000000000000025 1572852 1805000 0 0 :=
  B226u
private theorem B228u:Affine.GradeRegion 12 6 3 29374890000000000000000025 1572852 1805000 1 1 :=
  (zzJ (zzR 1572852 1629000 1 1 B215u (by decide)) (zzJ (zzR 1629000 1700000 1 1 B217u (by decide)) (zzR 1700000 1805000 1 1 B219u (by decide))))
private theorem B229u:Affine.GradeRegion 12 6 3 29374890000000000000000025 1572852 1805000 1 1 :=
  B228u
private theorem B230u:Affine.GradeRegion 12 6 3 29374890000000000000000025 1572852 1805000 2 2 :=
  (zzJ (zzR 1572852 1629000 2 2 B221u (by decide)) (zzJ (zzR 1629000 1700000 2 2 B223u (by decide)) (zzR 1700000 1805000 2 2 B225u (by decide))))
private theorem B231u:Affine.GradeRegion 12 6 3 29374890000000000000000025 1572852 1805000 2 2 :=
  B230u
theorem grade_a12_3_29374890000000000000000025:Affine.GradeRegion 12 6 3 29374890000000000000000025 1572852 1805000 0 2 :=
  (zzS B227u (zzS B229u B231u))
end Aster71.Bevel.Tilt
end
