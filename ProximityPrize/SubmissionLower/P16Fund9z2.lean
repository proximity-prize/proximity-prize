import ProximityPrize.SubmissionLower.P16Spring10
import ProximityPrize.SubmissionLower.P16Spring13
import ProximityPrize.SubmissionLower.P16Spring14
import ProximityPrize.SubmissionLower.P16Supply9
import ProximityPrize.SubmissionLower.P16SpringExtra7
import ProximityPrize.SubmissionLower.P16Spring24
import ProximityPrize.SubmissionLower.P16Spring1
import ProximityPrize.SubmissionLower.P16Spring34
import ProximityPrize.SubmissionLower.P16Spring38
import ProximityPrize.SubmissionLower.P16Spring5
import ProximityPrize.SubmissionLower.P16Spring8
import ProximityPrize.SubmissionLower.P16TaxChoice
import ProximityPrize.SubmissionLower.P16Spring0
import ProximityPrize.SubmissionLower.P16Fund9z1

set_option linter.all false
set_option Elab.async false

section UnitFund9z2
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset Biv Tests
theorem issue9x17p18025 : TaxBill 17 9 64000000000000000 18025000000000000 := by
  refine ⟨start9_17_18025,194,81,[],
    finalPath [0,0,2787647652058615460659856698335719650787328,544322253381273923584],⟨by decide,by decide,Or.inl launchstart9_17_18025⟩,Passstart9_17_18025.valid,?_⟩
  decide +kernel

theorem issue9x17p64000 : TaxBill 17 9 123200000000000000 64000000000000000 := by
  refine ⟨start9_17_64000,182,76,[],
    finalPath [51434574685497832949673750179101494224992064216751235473080320,66994815000490064774195658375761216520847360,103903596624146438606848],⟨by decide,by decide,Or.inl launchstart9_17_64000⟩,Passstart9_17_64000.valid,?_⟩
  decide +kernel

theorem paid9x17 : Funded 17 9 :=
  ⟨123200000000000000,(PayPath.tax (PayPath.tax PayPath.start issue9x17p18025) issue9x17p64000),by decide +kernel⟩

theorem issue9x18p18225 : TaxBill 18 9 55000000000000000 18225000000000000 := by
  refine ⟨start9_18_18225,206,86,[],
    finalPath [0,0,15955929514160239288071877867643895808,143305406301601792],⟨by decide,by decide,Or.inl launchstart9_18_18225⟩,Passstart9_18_18225.valid,?_⟩
  decide +kernel

theorem issue9x18p55000 : TaxBill 18 9 123200000000000000 55000000000000000 := by
  refine ⟨start9_18_55000,182,76,[],
    finalPath [6278634605072166521557929029315009217159883531543434493952,21783392614694945281773889977166180909056,103903592964971741368320],⟨by decide,by decide,Or.inl launchstart9_18_55000⟩,Passstart9_18_55000.valid,?_⟩
  decide +kernel

theorem paid9x18 : Funded 18 9 :=
  ⟨123200000000000000,(PayPath.tax (PayPath.tax PayPath.start issue9x18p18225) issue9x18p55000),by decide +kernel⟩

theorem issue9x19p18425 : TaxBill 19 9 55000000000000000 18425000000000000 := by
  refine ⟨start9_19_18425,206,86,[],
    finalPath [0,0,15955929514237610549750586171679866880,143305406301601792],⟨by decide,by decide,Or.inl launchstart9_19_18425⟩,Passstart9_19_18425.valid,?_⟩
  decide +kernel

theorem issue9x19p55000 : TaxBill 19 9 123200000000000000 55000000000000000 := by
  refine ⟨start9_19_55000,182,76,[],
    finalPath [13795827167766165844962250099894637802122101686169239552,5321131754883620117917353264109584384,11530341839546667008],⟨by decide,by decide,Or.inl launchstart9_19_55000⟩,Passstart9_19_55000.valid,?_⟩
  decide +kernel

theorem paid9x19 : Funded 19 9 :=
  ⟨123200000000000000,(PayPath.tax (PayPath.tax PayPath.start issue9x19p18425) issue9x19p55000),by decide +kernel⟩

theorem issue9x20p18625 : TaxBill 20 9 55000000000000000 18625000000000000 := by
  refine ⟨start9_20_18625,206,86,[],
    finalPath [0,0,8763268908862768899516164542070784,34643155877888],⟨by decide,by decide,Or.inl launchstart9_20_18625⟩,Passstart9_20_18625.valid,?_⟩
  decide +kernel

theorem issue9x20p55000 : TaxBill 20 9 123200000000000000 55000000000000000 := by
  refine ⟨start9_20_55000,182,76,[],
    finalPath [0,5321131754883620117914819989319188480,1127961709301760],⟨by decide,by decide,Or.inl launchstart9_20_55000⟩,Passstart9_20_55000.valid,?_⟩
  decide +kernel

theorem paid9x20 : Funded 20 9 :=
  ⟨123200000000000000,(PayPath.tax (PayPath.tax PayPath.start issue9x20p18625) issue9x20p55000),by decide +kernel⟩

theorem issue9x21p18765 : TaxBill 21 9 55000000000000000 18765000000000000 := by
  refine ⟨start9_21_18765,206,86,[],
    finalPath [2466886280154139429026097341869945447794039848960,2466886280154139431165567290341217755576204787712,2139469948462047810395293384704,34643155927040],⟨by decide,by decide,Or.inl launchstart9_21_18765⟩,Passstart9_21_18765.valid,?_⟩
  decide +kernel

theorem issue9x21p55000 : TaxBill 21 9 123200000000000000 55000000000000000 := by
  refine ⟨start9_21_55000,170,71,[],
    finalPath [0,8112963841460668169578900514406400,0],⟨by decide,by decide,Or.inl launchstart9_21_55000⟩,Passstart9_21_55000.valid,?_⟩
  decide +kernel

theorem paid9x21 : Funded 21 9 :=
  ⟨123200000000000000,(PayPath.tax (PayPath.tax PayPath.start issue9x21p18765) issue9x21p55000),by decide +kernel⟩

theorem issue9x22p18765 : TaxBill 22 9 55000000000000000 18765000000000000 := by
  refine ⟨start9_22_18765,206,86,[],
    finalPath [2466886280154139429026097341869945447794039848960,2466886280154139431165780042391392312813944832000,2139682700516834053651460816896,8539652096],⟨by decide,by decide,Or.inl launchstart9_22_18765⟩,Passstart9_22_18765.valid,?_⟩
  decide +kernel

theorem issue9x22p55000 : TaxBill 22 9 123200000000000000 55000000000000000 := by
  refine ⟨start9_22_55000,170,71,[],
    finalPath [0,0,0],⟨by decide,by decide,Or.inl launchstart9_22_55000⟩,Passstart9_22_55000.valid,?_⟩
  decide +kernel

theorem paid9x22 : Funded 22 9 :=
  ⟨123200000000000000,(PayPath.tax (PayPath.tax PayPath.start issue9x22p18765) issue9x22p55000),by decide +kernel⟩

theorem issue9x23p18765 : TaxBill 23 9 55000000000000000 18765000000000000 := by
  refine ⟨start9_23_18765,194,81,[],
    finalPath [2466886280154139429026097341869945447794039848960,602267158240756697061958018161960189236871168,522293742231007147193303040,8539635712],⟨by decide,by decide,Or.inl launchstart9_23_18765⟩,Passstart9_23_18765.valid,?_⟩
  decide +kernel

theorem issue9x23p55000 : TaxBill 23 9 123200000000000000 55000000000000000 := by
  refine ⟨start9_23_55000,158,66,[],
    finalPath [49012626809957239370050997820463226290176,10378826816252018688,32768],⟨by decide,by decide,Or.inl launchstart9_23_55000⟩,Passstart9_23_55000.valid,?_⟩
  decide +kernel

theorem paid9x23 : Funded 23 9 :=
  ⟨123200000000000000,(PayPath.tax (PayPath.tax PayPath.start issue9x23p18765) issue9x23p55000),by decide +kernel⟩

end Pine71.Tests
end
end UnitFund9z2

section UnitFunded9
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset Biv Tests
theorem fund9 (b : ℕ) (hl : 3≤b) (hh : b≤29) : Funded b 9 := by
  interval_cases b
  · exact paid9x3
  · exact paid9x4
  · exact paid9x5
  · exact paid9x6
  · exact paid9x7
  · exact paid9x8
  · exact paid9x9
  · exact paid9x10
  · exact paid9x11
  · exact paid9x12
  · exact paid9x13
  · exact paid9x14
  · exact paid9x15
  · exact paid9x16
  · exact paid9x17
  · exact paid9x18
  · exact paid9x19
  · exact paid9x20
  · exact paid9x21
  · exact paid9x22
  · exact paid9x23
  · exact paid9x24
  · exact paid9x25
  · exact paid9x26
  · exact paid9x27
  · exact paid9x28
  · exact paid9x29
end Pine71.Tests
end
end UnitFunded9
