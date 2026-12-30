import ProximityPrize.SubmissionLower.P16Spring12
import ProximityPrize.SubmissionLower.P16Spring13
import ProximityPrize.SubmissionLower.P16Spring14
import ProximityPrize.SubmissionLower.P16Supply26
import ProximityPrize.SubmissionLower.P16Spring5
import ProximityPrize.SubmissionLower.P16Spring10
import ProximityPrize.SubmissionLower.P16Spring28
import ProximityPrize.SubmissionLower.P16Spring1
import ProximityPrize.SubmissionLower.P16Spring6
import ProximityPrize.SubmissionLower.P16Spring8
import ProximityPrize.SubmissionLower.P16Supply37
import ProximityPrize.SubmissionLower.P16TaxChoice
import ProximityPrize.SubmissionLower.P16Spring0

set_option linter.all false
set_option Elab.async false

section UnitFund10z2
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset Biv Tests
theorem issue10x18p19850 : TaxBill 18 10 83500000000000000 19850000000000000 := by
  refine ⟨start10_18_19850,194,81,[],
    finalPath [694366758254223208997261701047944715661586909507630810529792000,602163687139713453633462509538838833944068096,56682236230740635320320],⟨by decide,by decide,Or.inl launchstart10_18_19850⟩,Passstart10_18_19850.valid,?_⟩
  decide +kernel

theorem issue10x18p83500 : TaxBill 18 10 175000000000000000 83500000000000000 := by
  refine ⟨start10_18_83500,158,66,[],
    finalPath [174237867389456354212302873942956322062336,56675324331349833154560],⟨by decide,by decide,Or.inl launchstart10_18_83500⟩,Passstart10_18_83500.valid,?_⟩
  decide +kernel

theorem paid10x18 : Funded 18 10 :=
  ⟨175000000000000000,(PayPath.tax (PayPath.tax PayPath.start issue10x18p19850) issue10x18p83500),by decide +kernel⟩

theorem issue10x19p20050 : TaxBill 19 10 83500000000000000 20050000000000000 := by
  refine ⟨start10_19_20050,206,86,[],
    finalPath [169523134339409963134097094982408145733309750570209884766208,602267158234589338839756960591832236806897664,56682236231015582388224],⟨by decide,by decide,Or.inl launchstart10_19_20050⟩,Passstart10_19_20050.valid,?_⟩
  decide +kernel

theorem issue10x19p83500 : TaxBill 19 10 175000000000000000 83500000000000000 := by
  refine ⟨start10_19_83500,158,66,[],
    finalPath [13295525935976975933757942291769589760,6932166413624803328],⟨by decide,by decide,Or.inl launchstart10_19_83500⟩,Passstart10_19_83500.valid,?_⟩
  decide +kernel

theorem paid10x19 : Funded 19 10 :=
  ⟨175000000000000000,(PayPath.tax (PayPath.tax PayPath.start issue10x19p20050) issue10x19p83500),by decide +kernel⟩

theorem issue10x20p20250 : TaxBill 20 10 83500000000000000 20250000000000000 := by
  refine ⟨start10_20_20250,194,81,[],
    finalPath [169523134339409963134097099850186450609710652317550193410048,43566779386628811998116177333073282596864,13837310404985913344],⟨by decide,by decide,Or.inl launchstart10_20_20250⟩,Passstart10_20_20250.valid,?_⟩
  decide +kernel

theorem issue10x20p83500 : TaxBill 20 10 175000000000000000 83500000000000000 := by
  refine ⟨start10_20_83500,158,66,[],
    finalPath [3245978127817204719871688966144000,14637385983721472],⟨by decide,by decide,Or.inl launchstart10_20_83500⟩,Passstart10_20_83500.valid,?_⟩
  decide +kernel

theorem paid10x20 : Funded 20 10 :=
  ⟨175000000000000000,(PayPath.tax (PayPath.tax PayPath.start issue10x20p20250) issue10x20p83500),by decide +kernel⟩

theorem issue10x21p20450 : TaxBill 21 10 83500000000000000 20450000000000000 := by
  refine ⟨start10_21_20450,191,80,[],
    finalPath [41387483969582510530785424767879812661020380924420816896,10636420748688674804227581806951530496,13837310404985913344],⟨by decide,by decide,Or.inl launchstart10_21_20450⟩,Passstart10_21_20450.valid,?_⟩
  decide +kernel

theorem issue10x21p83500 : TaxBill 21 10 175000000000000000 83500000000000000 := by
  refine ⟨start10_21_83500,158,66,[],
    finalPath [3245978127817204719871688966144000,687194767360],⟨by decide,by decide,Or.inl launchstart10_21_83500⟩,Passstart10_21_83500.valid,?_⟩
  decide +kernel

theorem paid10x21 : Funded 21 10 :=
  ⟨175000000000000000,(PayPath.tax (PayPath.tax PayPath.start issue10x21p20450) issue10x21p83500),by decide +kernel⟩

theorem issue10x22p20650 : TaxBill 22 10 83500000000000000 20650000000000000 := by
  refine ⟨start10_22_20650,194,81,[],
    finalPath [10104366203511355110055034821464703314424625463558144,10636420748688674804227581806951530496,2252349703749632],⟨by decide,by decide,Or.inl launchstart10_22_20650⟩,Passstart10_22_20650.valid,?_⟩
  decide +kernel

theorem issue10x22p83500 : TaxBill 22 10 175000000000000000 83500000000000000 := by
  refine ⟨start10_22_83500,158,66,[],
    finalPath [792591232937452040128760381440],⟨by decide,by decide,Or.inl launchstart10_22_83500⟩,Passstart10_22_83500.valid,?_⟩
  decide +kernel

theorem paid10x22 : Funded 22 10 :=
  ⟨175000000000000000,(PayPath.tax (PayPath.tax PayPath.start issue10x22p20650) issue10x22p83500),by decide +kernel⟩

theorem issue10x23p20850 : TaxBill 23 10 83500000000000000 20850000000000000 := by
  refine ⟨start10_23_20850,217,91,[],
    finalPath [10104366203511355110055035343720657387944428936626176,8764140631459148991266835545456640,2252349703749632],⟨by decide,by decide,Or.inl launchstart10_23_20850⟩,Passstart10_23_20850.valid,?_⟩
  decide +kernel

theorem issue10x23p83500 : TaxBill 23 10 175000000000000000 83500000000000000 := by
  refine ⟨start10_23_83500,158,66,[],
    finalPath [309607794808664193320878080],⟨by decide,by decide,Or.inl launchstart10_23_83500⟩,Passstart10_23_83500.valid,?_⟩
  decide +kernel

theorem paid10x23 : Funded 23 10 :=
  ⟨175000000000000000,(PayPath.tax (PayPath.tax PayPath.start issue10x23p20850) issue10x23p83500),by decide +kernel⟩

theorem issue10x24p20850 : TaxBill 24 10 83500000000000000 20850000000000000 := by
  refine ⟨start10_24_20850,206,86,[],
    finalPath [2466886280154139431165257729755082562819726508032,2596782409347820997125324708773888,3378249610592256],⟨by decide,by decide,Or.inl launchstart10_24_20850⟩,Passstart10_24_20850.valid,?_⟩
  decide +kernel

theorem issue10x24p83500 : TaxBill 24 10 175000000000000000 83500000000000000 := by
  refine ⟨start10_24_83500,146,61,[],
    finalPath [14170558213122756182016],⟨by decide,by decide,Or.inl launchstart10_24_83500⟩,Passstart10_24_83500.valid,?_⟩
  decide +kernel

theorem paid10x24 : Funded 24 10 :=
  ⟨175000000000000000,(PayPath.tax (PayPath.tax PayPath.start issue10x24p20850) issue10x24p83500),by decide +kernel⟩

end Pine71.Tests
end
end UnitFund10z2

section UnitFunded10
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset Biv Tests
theorem fund10 (b : ℕ) (hl : 4≤b) (hh : b≤30) : Funded b 10 := by
  interval_cases b
  · exact paid10x4
  · exact paid10x5
  · exact paid10x6
  · exact paid10x7
  · exact paid10x8
  · exact paid10x9
  · exact paid10x10
  · exact paid10x11
  · exact paid10x12
  · exact paid10x13
  · exact paid10x14
  · exact paid10x15
  · exact paid10x16
  · exact paid10x17
  · exact paid10x18
  · exact paid10x19
  · exact paid10x20
  · exact paid10x21
  · exact paid10x22
  · exact paid10x23
  · exact paid10x24
  · exact paid10x25
  · exact paid10x26
  · exact paid10x27
  · exact paid10x28
  · exact paid10x29
  · exact paid10x30
end Pine71.Tests
end
end UnitFunded10
