import ProximityPrize.SubmissionLower.Arc119
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 46000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical

theorem sail7_4 : Page 4 7 8059 3090 34299 87 51802402665777209 := by
  refine run_page (i:=185) (x:=615571) (xs:=[
    ⟨195,616037⟩,
    ⟨223,621375⟩,
    ⟨271,638639⟩,
    ⟨337,670738⟩,
    ⟨422,719317⟩,
    ⟨527,785886⟩,
    ⟨650,870091⟩,
    ⟨792,973472⟩,
    ⟨953,1096781⟩,
    ⟨1133,1240479⟩,
    ⟨1332,1404732⟩,
    ⟨1550,1589477⟩,
    ⟨1787,1794507⟩,
    ⟨2042,2018660⟩,
    ⟨2317,2273221⟩,
    ⟨2611,2547763⟩,
    ⟨2923,2839129⟩,
    ⟨3255,3149182⟩,
    ⟨3605,3476053⟩]) (by decide +kernel) ?_
  intro q hi hq
  change 3≤q at hi
  interval_cases q <;> decide +kernel

theorem sail7_4blk0 : Coverage 4 7 8059 3090 34299 87 51802402665777209 524284 1710860 :=
  agree (xs:=[
    ⟨6683,144,895118,71444213407420⟩,
    ⟨6739,137,1015328,73830727174332⟩,
    ⟨6803,136,1106434,75746466998254⟩,
    ⟨6849,133,1193514,77528309890187⟩,
    ⟨6904,133,1266747,79075615470115⟩,
    ⟨6935,130,1339062,80552274474455⟩,
    ⟨6976,129,1405998,81948241469918⟩,
    ⟨6998,126,1471237,83283901343989⟩,
    ⟨7044,126,1535862,84630090526746⟩,
    ⟨7086,126,1594867,85875724168761⟩,
    ⟨7099,123,1653304,87069996233021⟩,
    ⟨7139,123,1710859,88271931048481⟩]) sail7_4 (by decide +kernel)

theorem sail7_4blk12 : Coverage 4 7 8059 3090 34299 87 51802402665777209 1710860 1962632 :=
  agree (xs:=[
    ⟨7177,123,1765536,89420775854666⟩,
    ⟨7173,119,1820018,90524445557028⟩,
    ⟨7209,119,1873545,91641165379314⟩,
    ⟨7244,119,1925584,92732851768395⟩,
    ⟨6931,89,1962631,93265207746820⟩]) sail7_4 (by decide +kernel)

theorem sailPlan7_4 : Plan 4 7 :=
  assemble sail7_4 (Coverage.join sail7_4blk0 sail7_4blk12)

end Aster71.Swell
end
