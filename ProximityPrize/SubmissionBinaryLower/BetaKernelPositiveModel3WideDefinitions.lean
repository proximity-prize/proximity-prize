import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveModel3PackedLaws
import ProximityPrize.SubmissionBinaryLower.BetaKernelJ0Sums
import ProximityPrize.SubmissionBinaryLower.BetaKernelJ0PaletteValues
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint3
open BetaKernelPositiveModel3Rows
open scoped Classical BigOperators
set_option maxHeartbeats 6500000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
noncomputable def packedExcess {v : Fin 4} (P : PackedInput v) (H : ℤ) : ℤ :=
  (∑ c,let t:=P.exteriorBucket .largeOrder c; t.tau-H*t.count)+
  (∑ k,∑ c,let t:=P.originalBucket .largeOrder k c; t.tau-H*t.count)

noncomputable def packedOriginalCost {v : Fin 4} (P : PackedInput v) (k : Fin 3) : ℤ :=
  packedOriginalCount P k+
  (∑ i,(if (nodePalette.get i).kind=nodeKindOfIndex k then (1:ℤ) else 0)*P.nodePole i)+
    (P.originalBig k).count

noncomputable def packedEligibleHigh {v : Fin 4} (P : PackedInput v) : ℤ :=
  (∑ i,if ((boundedOriginalPalette v .H).get i).leading≤1 ∧
       0<((boundedOriginalPalette v .H).get i).order then P.nodeColumn .H i else 0)+
  ((∑ c,(P.originalBucket .remainder 0 c).count)+
   (∑ c,(P.originalBucket .highPole 0 c).count)+
   (∑ c,(P.originalBucket .largeOrder 0 c).count))

theorem sumOriginalKinds (P : PackedInput 3) (f : LevelOneRootColumn → ℤ) :
    (∑ k : Fin 3, ∑ i, f ((boundedOriginalPalette 3 (nodeKindOfIndex k)).get i) *
       P.nodeColumn (nodeKindOfIndex k) i) =
      (∑ i, f ((boundedOriginalPalette 3 .H).get i) * P.nodeColumn .H i) + (∑ i, f ((boundedOriginalPalette 3 .T).get i) * P.nodeColumn .T i) + (∑ i, f ((boundedOriginalPalette 3 .B).get i) * P.nodeColumn .B i) := by
  rw [Fin.sum_univ_three]
  rfl

def ordinalExt (i : Fin 81) : Fin (boundedExteriorPalette 3).length := ⟨i.val,by
  rw [show (boundedExteriorPalette 3).length=81 by decide +kernel]; exact i.isLt⟩
theorem sumOrdinalExt {M : Type*} [AddCommMonoid M] (f : Fin (boundedExteriorPalette 3).length → M) :
    (∑ i,f i)=(∑ i : Fin 81,f (ordinalExt i)) := by
  apply Fintype.sum_equiv (finCongr (show (boundedExteriorPalette 3).length=81 by decide +kernel))
  intro i; apply congrArg f; apply Fin.ext; rfl

theorem knownExt0leading : ((boundedExteriorPalette 3).get (ordinalExt 0)).leading=25 := rfl
theorem knownExt0middle : ((boundedExteriorPalette 3).get (ordinalExt 0)).middle=23 := rfl
theorem knownExt0order : ((boundedExteriorPalette 3).get (ordinalExt 0)).order=-3 := rfl
theorem knownExt1leading : ((boundedExteriorPalette 3).get (ordinalExt 1)).leading=27 := rfl
theorem knownExt1middle : ((boundedExteriorPalette 3).get (ordinalExt 1)).middle=21 := rfl
theorem knownExt1order : ((boundedExteriorPalette 3).get (ordinalExt 1)).order=-3 := rfl
theorem knownExt2leading : ((boundedExteriorPalette 3).get (ordinalExt 2)).leading=29 := rfl
theorem knownExt2middle : ((boundedExteriorPalette 3).get (ordinalExt 2)).middle=19 := rfl
theorem knownExt2order : ((boundedExteriorPalette 3).get (ordinalExt 2)).order=-3 := rfl
theorem knownExt3leading : ((boundedExteriorPalette 3).get (ordinalExt 3)).leading=31 := rfl
theorem knownExt3middle : ((boundedExteriorPalette 3).get (ordinalExt 3)).middle=17 := rfl
theorem knownExt3order : ((boundedExteriorPalette 3).get (ordinalExt 3)).order=-3 := rfl
theorem knownExt4leading : ((boundedExteriorPalette 3).get (ordinalExt 4)).leading=33 := rfl
theorem knownExt4middle : ((boundedExteriorPalette 3).get (ordinalExt 4)).middle=15 := rfl
theorem knownExt4order : ((boundedExteriorPalette 3).get (ordinalExt 4)).order=-3 := rfl
theorem knownExt5leading : ((boundedExteriorPalette 3).get (ordinalExt 5)).leading=35 := rfl
theorem knownExt5middle : ((boundedExteriorPalette 3).get (ordinalExt 5)).middle=13 := rfl
theorem knownExt5order : ((boundedExteriorPalette 3).get (ordinalExt 5)).order=-3 := rfl
theorem knownExt6leading : ((boundedExteriorPalette 3).get (ordinalExt 6)).leading=37 := rfl
theorem knownExt6middle : ((boundedExteriorPalette 3).get (ordinalExt 6)).middle=11 := rfl
theorem knownExt6order : ((boundedExteriorPalette 3).get (ordinalExt 6)).order=-3 := rfl
theorem knownExt7leading : ((boundedExteriorPalette 3).get (ordinalExt 7)).leading=39 := rfl
theorem knownExt7middle : ((boundedExteriorPalette 3).get (ordinalExt 7)).middle=9 := rfl
theorem knownExt7order : ((boundedExteriorPalette 3).get (ordinalExt 7)).order=-3 := rfl
theorem knownExt8leading : ((boundedExteriorPalette 3).get (ordinalExt 8)).leading=41 := rfl
theorem knownExt8middle : ((boundedExteriorPalette 3).get (ordinalExt 8)).middle=7 := rfl
theorem knownExt8order : ((boundedExteriorPalette 3).get (ordinalExt 8)).order=-3 := rfl
theorem knownExt9leading : ((boundedExteriorPalette 3).get (ordinalExt 9)).leading=43 := rfl
theorem knownExt9middle : ((boundedExteriorPalette 3).get (ordinalExt 9)).middle=5 := rfl
theorem knownExt9order : ((boundedExteriorPalette 3).get (ordinalExt 9)).order=-3 := rfl
theorem knownExt10leading : ((boundedExteriorPalette 3).get (ordinalExt 10)).leading=45 := rfl
theorem knownExt10middle : ((boundedExteriorPalette 3).get (ordinalExt 10)).middle=3 := rfl
theorem knownExt10order : ((boundedExteriorPalette 3).get (ordinalExt 10)).order=-3 := rfl
theorem knownExt11leading : ((boundedExteriorPalette 3).get (ordinalExt 11)).leading=47 := rfl
theorem knownExt11middle : ((boundedExteriorPalette 3).get (ordinalExt 11)).middle=1 := rfl
theorem knownExt11order : ((boundedExteriorPalette 3).get (ordinalExt 11)).order=-3 := rfl
theorem knownExt12leading : ((boundedExteriorPalette 3).get (ordinalExt 12)).leading=22 := rfl
theorem knownExt12middle : ((boundedExteriorPalette 3).get (ordinalExt 12)).middle=20 := rfl
theorem knownExt12order : ((boundedExteriorPalette 3).get (ordinalExt 12)).order=-2 := rfl
theorem knownExt13leading : ((boundedExteriorPalette 3).get (ordinalExt 13)).leading=24 := rfl
theorem knownExt13middle : ((boundedExteriorPalette 3).get (ordinalExt 13)).middle=18 := rfl
theorem knownExt13order : ((boundedExteriorPalette 3).get (ordinalExt 13)).order=-2 := rfl
theorem knownExt14leading : ((boundedExteriorPalette 3).get (ordinalExt 14)).leading=26 := rfl
theorem knownExt14middle : ((boundedExteriorPalette 3).get (ordinalExt 14)).middle=16 := rfl
theorem knownExt14order : ((boundedExteriorPalette 3).get (ordinalExt 14)).order=-2 := rfl
theorem knownExt15leading : ((boundedExteriorPalette 3).get (ordinalExt 15)).leading=28 := rfl
theorem knownExt15middle : ((boundedExteriorPalette 3).get (ordinalExt 15)).middle=14 := rfl
theorem knownExt15order : ((boundedExteriorPalette 3).get (ordinalExt 15)).order=-2 := rfl
theorem knownExt16leading : ((boundedExteriorPalette 3).get (ordinalExt 16)).leading=30 := rfl
theorem knownExt16middle : ((boundedExteriorPalette 3).get (ordinalExt 16)).middle=12 := rfl
theorem knownExt16order : ((boundedExteriorPalette 3).get (ordinalExt 16)).order=-2 := rfl
theorem knownExt17leading : ((boundedExteriorPalette 3).get (ordinalExt 17)).leading=32 := rfl
theorem knownExt17middle : ((boundedExteriorPalette 3).get (ordinalExt 17)).middle=10 := rfl
theorem knownExt17order : ((boundedExteriorPalette 3).get (ordinalExt 17)).order=-2 := rfl
theorem knownExt18leading : ((boundedExteriorPalette 3).get (ordinalExt 18)).leading=34 := rfl
theorem knownExt18middle : ((boundedExteriorPalette 3).get (ordinalExt 18)).middle=8 := rfl
theorem knownExt18order : ((boundedExteriorPalette 3).get (ordinalExt 18)).order=-2 := rfl
theorem knownExt19leading : ((boundedExteriorPalette 3).get (ordinalExt 19)).leading=36 := rfl
theorem knownExt19middle : ((boundedExteriorPalette 3).get (ordinalExt 19)).middle=6 := rfl
theorem knownExt19order : ((boundedExteriorPalette 3).get (ordinalExt 19)).order=-2 := rfl
theorem knownExt20leading : ((boundedExteriorPalette 3).get (ordinalExt 20)).leading=38 := rfl
theorem knownExt20middle : ((boundedExteriorPalette 3).get (ordinalExt 20)).middle=4 := rfl
theorem knownExt20order : ((boundedExteriorPalette 3).get (ordinalExt 20)).order=-2 := rfl
theorem knownExt21leading : ((boundedExteriorPalette 3).get (ordinalExt 21)).leading=40 := rfl
theorem knownExt21middle : ((boundedExteriorPalette 3).get (ordinalExt 21)).middle=2 := rfl
theorem knownExt21order : ((boundedExteriorPalette 3).get (ordinalExt 21)).order=-2 := rfl
theorem knownExt22leading : ((boundedExteriorPalette 3).get (ordinalExt 22)).leading=42 := rfl
theorem knownExt22middle : ((boundedExteriorPalette 3).get (ordinalExt 22)).middle=0 := rfl
theorem knownExt22order : ((boundedExteriorPalette 3).get (ordinalExt 22)).order=-2 := rfl
theorem knownExt23leading : ((boundedExteriorPalette 3).get (ordinalExt 23)).leading=19 := rfl
theorem knownExt23middle : ((boundedExteriorPalette 3).get (ordinalExt 23)).middle=19 := rfl
theorem knownExt23order : ((boundedExteriorPalette 3).get (ordinalExt 23)).order=-1 := rfl
theorem knownExt24leading : ((boundedExteriorPalette 3).get (ordinalExt 24)).leading=21 := rfl
theorem knownExt24middle : ((boundedExteriorPalette 3).get (ordinalExt 24)).middle=17 := rfl
theorem knownExt24order : ((boundedExteriorPalette 3).get (ordinalExt 24)).order=-1 := rfl
theorem knownExt25leading : ((boundedExteriorPalette 3).get (ordinalExt 25)).leading=23 := rfl
theorem knownExt25middle : ((boundedExteriorPalette 3).get (ordinalExt 25)).middle=15 := rfl
theorem knownExt25order : ((boundedExteriorPalette 3).get (ordinalExt 25)).order=-1 := rfl
theorem knownExt26leading : ((boundedExteriorPalette 3).get (ordinalExt 26)).leading=25 := rfl
theorem knownExt26middle : ((boundedExteriorPalette 3).get (ordinalExt 26)).middle=13 := rfl
theorem knownExt26order : ((boundedExteriorPalette 3).get (ordinalExt 26)).order=-1 := rfl
theorem knownExt27leading : ((boundedExteriorPalette 3).get (ordinalExt 27)).leading=27 := rfl
theorem knownExt27middle : ((boundedExteriorPalette 3).get (ordinalExt 27)).middle=11 := rfl
theorem knownExt27order : ((boundedExteriorPalette 3).get (ordinalExt 27)).order=-1 := rfl
theorem knownExt28leading : ((boundedExteriorPalette 3).get (ordinalExt 28)).leading=29 := rfl
theorem knownExt28middle : ((boundedExteriorPalette 3).get (ordinalExt 28)).middle=9 := rfl
theorem knownExt28order : ((boundedExteriorPalette 3).get (ordinalExt 28)).order=-1 := rfl
theorem knownExt29leading : ((boundedExteriorPalette 3).get (ordinalExt 29)).leading=31 := rfl
theorem knownExt29middle : ((boundedExteriorPalette 3).get (ordinalExt 29)).middle=7 := rfl
theorem knownExt29order : ((boundedExteriorPalette 3).get (ordinalExt 29)).order=-1 := rfl
theorem knownExt30leading : ((boundedExteriorPalette 3).get (ordinalExt 30)).leading=33 := rfl
theorem knownExt30middle : ((boundedExteriorPalette 3).get (ordinalExt 30)).middle=5 := rfl
theorem knownExt30order : ((boundedExteriorPalette 3).get (ordinalExt 30)).order=-1 := rfl
theorem knownExt31leading : ((boundedExteriorPalette 3).get (ordinalExt 31)).leading=35 := rfl
theorem knownExt31middle : ((boundedExteriorPalette 3).get (ordinalExt 31)).middle=3 := rfl
theorem knownExt31order : ((boundedExteriorPalette 3).get (ordinalExt 31)).order=-1 := rfl
theorem knownExt32leading : ((boundedExteriorPalette 3).get (ordinalExt 32)).leading=37 := rfl
theorem knownExt32middle : ((boundedExteriorPalette 3).get (ordinalExt 32)).middle=1 := rfl
theorem knownExt32order : ((boundedExteriorPalette 3).get (ordinalExt 32)).order=-1 := rfl
theorem knownExt33leading : ((boundedExteriorPalette 3).get (ordinalExt 33)).leading=42 := rfl
theorem knownExt33middle : ((boundedExteriorPalette 3).get (ordinalExt 33)).middle=0 := rfl
theorem knownExt33order : ((boundedExteriorPalette 3).get (ordinalExt 33)).order=-1 := rfl
theorem knownExt34leading : ((boundedExteriorPalette 3).get (ordinalExt 34)).leading=16 := rfl
theorem knownExt34middle : ((boundedExteriorPalette 3).get (ordinalExt 34)).middle=16 := rfl
theorem knownExt34order : ((boundedExteriorPalette 3).get (ordinalExt 34)).order=0 := rfl
theorem knownExt35leading : ((boundedExteriorPalette 3).get (ordinalExt 35)).leading=18 := rfl
theorem knownExt35middle : ((boundedExteriorPalette 3).get (ordinalExt 35)).middle=14 := rfl
theorem knownExt35order : ((boundedExteriorPalette 3).get (ordinalExt 35)).order=0 := rfl
theorem knownExt36leading : ((boundedExteriorPalette 3).get (ordinalExt 36)).leading=20 := rfl
theorem knownExt36middle : ((boundedExteriorPalette 3).get (ordinalExt 36)).middle=12 := rfl
theorem knownExt36order : ((boundedExteriorPalette 3).get (ordinalExt 36)).order=0 := rfl
theorem knownExt37leading : ((boundedExteriorPalette 3).get (ordinalExt 37)).leading=22 := rfl
theorem knownExt37middle : ((boundedExteriorPalette 3).get (ordinalExt 37)).middle=10 := rfl
theorem knownExt37order : ((boundedExteriorPalette 3).get (ordinalExt 37)).order=0 := rfl
theorem knownExt38leading : ((boundedExteriorPalette 3).get (ordinalExt 38)).leading=24 := rfl
theorem knownExt38middle : ((boundedExteriorPalette 3).get (ordinalExt 38)).middle=8 := rfl
theorem knownExt38order : ((boundedExteriorPalette 3).get (ordinalExt 38)).order=0 := rfl
theorem knownExt39leading : ((boundedExteriorPalette 3).get (ordinalExt 39)).leading=26 := rfl
theorem knownExt39middle : ((boundedExteriorPalette 3).get (ordinalExt 39)).middle=6 := rfl
theorem knownExt39order : ((boundedExteriorPalette 3).get (ordinalExt 39)).order=0 := rfl
theorem knownExt40leading : ((boundedExteriorPalette 3).get (ordinalExt 40)).leading=28 := rfl
theorem knownExt40middle : ((boundedExteriorPalette 3).get (ordinalExt 40)).middle=4 := rfl
theorem knownExt40order : ((boundedExteriorPalette 3).get (ordinalExt 40)).order=0 := rfl
theorem knownExt41leading : ((boundedExteriorPalette 3).get (ordinalExt 41)).leading=30 := rfl
theorem knownExt41middle : ((boundedExteriorPalette 3).get (ordinalExt 41)).middle=2 := rfl
theorem knownExt41order : ((boundedExteriorPalette 3).get (ordinalExt 41)).order=0 := rfl
theorem knownExt42leading : ((boundedExteriorPalette 3).get (ordinalExt 42)).leading=32 := rfl
theorem knownExt42middle : ((boundedExteriorPalette 3).get (ordinalExt 42)).middle=0 := rfl
theorem knownExt42order : ((boundedExteriorPalette 3).get (ordinalExt 42)).order=0 := rfl
theorem knownExt43leading : ((boundedExteriorPalette 3).get (ordinalExt 43)).leading=14 := rfl
theorem knownExt43middle : ((boundedExteriorPalette 3).get (ordinalExt 43)).middle=18 := rfl
theorem knownExt43order : ((boundedExteriorPalette 3).get (ordinalExt 43)).order=1 := rfl
theorem knownExt44leading : ((boundedExteriorPalette 3).get (ordinalExt 44)).leading=15 := rfl
theorem knownExt44middle : ((boundedExteriorPalette 3).get (ordinalExt 44)).middle=13 := rfl
theorem knownExt44order : ((boundedExteriorPalette 3).get (ordinalExt 44)).order=1 := rfl
theorem knownExt45leading : ((boundedExteriorPalette 3).get (ordinalExt 45)).leading=17 := rfl
theorem knownExt45middle : ((boundedExteriorPalette 3).get (ordinalExt 45)).middle=11 := rfl
theorem knownExt45order : ((boundedExteriorPalette 3).get (ordinalExt 45)).order=1 := rfl
theorem knownExt46leading : ((boundedExteriorPalette 3).get (ordinalExt 46)).leading=19 := rfl
theorem knownExt46middle : ((boundedExteriorPalette 3).get (ordinalExt 46)).middle=9 := rfl
theorem knownExt46order : ((boundedExteriorPalette 3).get (ordinalExt 46)).order=1 := rfl
theorem knownExt47leading : ((boundedExteriorPalette 3).get (ordinalExt 47)).leading=21 := rfl
theorem knownExt47middle : ((boundedExteriorPalette 3).get (ordinalExt 47)).middle=7 := rfl
theorem knownExt47order : ((boundedExteriorPalette 3).get (ordinalExt 47)).order=1 := rfl
theorem knownExt48leading : ((boundedExteriorPalette 3).get (ordinalExt 48)).leading=23 := rfl
theorem knownExt48middle : ((boundedExteriorPalette 3).get (ordinalExt 48)).middle=5 := rfl
theorem knownExt48order : ((boundedExteriorPalette 3).get (ordinalExt 48)).order=1 := rfl
theorem knownExt49leading : ((boundedExteriorPalette 3).get (ordinalExt 49)).leading=25 := rfl
theorem knownExt49middle : ((boundedExteriorPalette 3).get (ordinalExt 49)).middle=3 := rfl
theorem knownExt49order : ((boundedExteriorPalette 3).get (ordinalExt 49)).order=1 := rfl
theorem knownExt50leading : ((boundedExteriorPalette 3).get (ordinalExt 50)).leading=27 := rfl
theorem knownExt50middle : ((boundedExteriorPalette 3).get (ordinalExt 50)).middle=1 := rfl
theorem knownExt50order : ((boundedExteriorPalette 3).get (ordinalExt 50)).order=1 := rfl
theorem knownExt51leading : ((boundedExteriorPalette 3).get (ordinalExt 51)).leading=32 := rfl
theorem knownExt51middle : ((boundedExteriorPalette 3).get (ordinalExt 51)).middle=0 := rfl
theorem knownExt51order : ((boundedExteriorPalette 3).get (ordinalExt 51)).order=1 := rfl
theorem knownExt52leading : ((boundedExteriorPalette 3).get (ordinalExt 52)).leading=12 := rfl
theorem knownExt52middle : ((boundedExteriorPalette 3).get (ordinalExt 52)).middle=10 := rfl
theorem knownExt52order : ((boundedExteriorPalette 3).get (ordinalExt 52)).order=2 := rfl
theorem knownExt53leading : ((boundedExteriorPalette 3).get (ordinalExt 53)).leading=14 := rfl
theorem knownExt53middle : ((boundedExteriorPalette 3).get (ordinalExt 53)).middle=8 := rfl
theorem knownExt53order : ((boundedExteriorPalette 3).get (ordinalExt 53)).order=2 := rfl
theorem knownExt54leading : ((boundedExteriorPalette 3).get (ordinalExt 54)).leading=16 := rfl
theorem knownExt54middle : ((boundedExteriorPalette 3).get (ordinalExt 54)).middle=6 := rfl
theorem knownExt54order : ((boundedExteriorPalette 3).get (ordinalExt 54)).order=2 := rfl
theorem knownExt55leading : ((boundedExteriorPalette 3).get (ordinalExt 55)).leading=18 := rfl
theorem knownExt55middle : ((boundedExteriorPalette 3).get (ordinalExt 55)).middle=4 := rfl
theorem knownExt55order : ((boundedExteriorPalette 3).get (ordinalExt 55)).order=2 := rfl
theorem knownExt56leading : ((boundedExteriorPalette 3).get (ordinalExt 56)).leading=20 := rfl
theorem knownExt56middle : ((boundedExteriorPalette 3).get (ordinalExt 56)).middle=2 := rfl
theorem knownExt56order : ((boundedExteriorPalette 3).get (ordinalExt 56)).order=2 := rfl
theorem knownExt57leading : ((boundedExteriorPalette 3).get (ordinalExt 57)).leading=22 := rfl
theorem knownExt57middle : ((boundedExteriorPalette 3).get (ordinalExt 57)).middle=0 := rfl
theorem knownExt57order : ((boundedExteriorPalette 3).get (ordinalExt 57)).order=2 := rfl
theorem knownExt58leading : ((boundedExteriorPalette 3).get (ordinalExt 58)).leading=9 := rfl
theorem knownExt58middle : ((boundedExteriorPalette 3).get (ordinalExt 58)).middle=9 := rfl
theorem knownExt58order : ((boundedExteriorPalette 3).get (ordinalExt 58)).order=3 := rfl
theorem knownExt59leading : ((boundedExteriorPalette 3).get (ordinalExt 59)).leading=11 := rfl
theorem knownExt59middle : ((boundedExteriorPalette 3).get (ordinalExt 59)).middle=7 := rfl
theorem knownExt59order : ((boundedExteriorPalette 3).get (ordinalExt 59)).order=3 := rfl
theorem knownExt60leading : ((boundedExteriorPalette 3).get (ordinalExt 60)).leading=13 := rfl
theorem knownExt60middle : ((boundedExteriorPalette 3).get (ordinalExt 60)).middle=5 := rfl
theorem knownExt60order : ((boundedExteriorPalette 3).get (ordinalExt 60)).order=3 := rfl
theorem knownExt61leading : ((boundedExteriorPalette 3).get (ordinalExt 61)).leading=15 := rfl
theorem knownExt61middle : ((boundedExteriorPalette 3).get (ordinalExt 61)).middle=3 := rfl
theorem knownExt61order : ((boundedExteriorPalette 3).get (ordinalExt 61)).order=3 := rfl
theorem knownExt62leading : ((boundedExteriorPalette 3).get (ordinalExt 62)).leading=17 := rfl
theorem knownExt62middle : ((boundedExteriorPalette 3).get (ordinalExt 62)).middle=1 := rfl
theorem knownExt62order : ((boundedExteriorPalette 3).get (ordinalExt 62)).order=3 := rfl
theorem knownExt63leading : ((boundedExteriorPalette 3).get (ordinalExt 63)).leading=22 := rfl
theorem knownExt63middle : ((boundedExteriorPalette 3).get (ordinalExt 63)).middle=0 := rfl
theorem knownExt63order : ((boundedExteriorPalette 3).get (ordinalExt 63)).order=3 := rfl
theorem knownExt64leading : ((boundedExteriorPalette 3).get (ordinalExt 64)).leading=6 := rfl
theorem knownExt64middle : ((boundedExteriorPalette 3).get (ordinalExt 64)).middle=6 := rfl
theorem knownExt64order : ((boundedExteriorPalette 3).get (ordinalExt 64)).order=4 := rfl
theorem knownExt65leading : ((boundedExteriorPalette 3).get (ordinalExt 65)).leading=8 := rfl
theorem knownExt65middle : ((boundedExteriorPalette 3).get (ordinalExt 65)).middle=4 := rfl
theorem knownExt65order : ((boundedExteriorPalette 3).get (ordinalExt 65)).order=4 := rfl
theorem knownExt66leading : ((boundedExteriorPalette 3).get (ordinalExt 66)).leading=10 := rfl
theorem knownExt66middle : ((boundedExteriorPalette 3).get (ordinalExt 66)).middle=2 := rfl
theorem knownExt66order : ((boundedExteriorPalette 3).get (ordinalExt 66)).order=4 := rfl
theorem knownExt67leading : ((boundedExteriorPalette 3).get (ordinalExt 67)).leading=12 := rfl
theorem knownExt67middle : ((boundedExteriorPalette 3).get (ordinalExt 67)).middle=0 := rfl
theorem knownExt67order : ((boundedExteriorPalette 3).get (ordinalExt 67)).order=4 := rfl
theorem knownExt68leading : ((boundedExteriorPalette 3).get (ordinalExt 68)).leading=4 := rfl
theorem knownExt68middle : ((boundedExteriorPalette 3).get (ordinalExt 68)).middle=8 := rfl
theorem knownExt68order : ((boundedExteriorPalette 3).get (ordinalExt 68)).order=5 := rfl
theorem knownExt69leading : ((boundedExteriorPalette 3).get (ordinalExt 69)).leading=5 := rfl
theorem knownExt69middle : ((boundedExteriorPalette 3).get (ordinalExt 69)).middle=3 := rfl
theorem knownExt69order : ((boundedExteriorPalette 3).get (ordinalExt 69)).order=5 := rfl
theorem knownExt70leading : ((boundedExteriorPalette 3).get (ordinalExt 70)).leading=7 := rfl
theorem knownExt70middle : ((boundedExteriorPalette 3).get (ordinalExt 70)).middle=1 := rfl
theorem knownExt70order : ((boundedExteriorPalette 3).get (ordinalExt 70)).order=5 := rfl
theorem knownExt71leading : ((boundedExteriorPalette 3).get (ordinalExt 71)).leading=12 := rfl
theorem knownExt71middle : ((boundedExteriorPalette 3).get (ordinalExt 71)).middle=0 := rfl
theorem knownExt71order : ((boundedExteriorPalette 3).get (ordinalExt 71)).order=5 := rfl
theorem knownExt72leading : ((boundedExteriorPalette 3).get (ordinalExt 72)).leading=2 := rfl
theorem knownExt72middle : ((boundedExteriorPalette 3).get (ordinalExt 72)).middle=0 := rfl
theorem knownExt72order : ((boundedExteriorPalette 3).get (ordinalExt 72)).order=6 := rfl
theorem knownExt73leading : ((boundedExteriorPalette 3).get (ordinalExt 73)).leading=0 := rfl
theorem knownExt73middle : ((boundedExteriorPalette 3).get (ordinalExt 73)).middle=2 := rfl
theorem knownExt73order : ((boundedExteriorPalette 3).get (ordinalExt 73)).order=7 := rfl
theorem knownExt74leading : ((boundedExteriorPalette 3).get (ordinalExt 74)).leading=1 := rfl
theorem knownExt74middle : ((boundedExteriorPalette 3).get (ordinalExt 74)).middle=1 := rfl
theorem knownExt74order : ((boundedExteriorPalette 3).get (ordinalExt 74)).order=7 := rfl
theorem knownExt75leading : ((boundedExteriorPalette 3).get (ordinalExt 75)).leading=2 := rfl
theorem knownExt75middle : ((boundedExteriorPalette 3).get (ordinalExt 75)).middle=0 := rfl
theorem knownExt75order : ((boundedExteriorPalette 3).get (ordinalExt 75)).order=7 := rfl
theorem knownExt76leading : ((boundedExteriorPalette 3).get (ordinalExt 76)).leading=0 := rfl
theorem knownExt76middle : ((boundedExteriorPalette 3).get (ordinalExt 76)).middle=0 := rfl
theorem knownExt76order : ((boundedExteriorPalette 3).get (ordinalExt 76)).order=8 := rfl
theorem knownExt77leading : ((boundedExteriorPalette 3).get (ordinalExt 77)).leading=0 := rfl
theorem knownExt77middle : ((boundedExteriorPalette 3).get (ordinalExt 77)).middle=0 := rfl
theorem knownExt77order : ((boundedExteriorPalette 3).get (ordinalExt 77)).order=9 := rfl
theorem knownExt78leading : ((boundedExteriorPalette 3).get (ordinalExt 78)).leading=0 := rfl
theorem knownExt78middle : ((boundedExteriorPalette 3).get (ordinalExt 78)).middle=0 := rfl
theorem knownExt78order : ((boundedExteriorPalette 3).get (ordinalExt 78)).order=10 := rfl
theorem knownExt79leading : ((boundedExteriorPalette 3).get (ordinalExt 79)).leading=0 := rfl
theorem knownExt79middle : ((boundedExteriorPalette 3).get (ordinalExt 79)).middle=0 := rfl
theorem knownExt79order : ((boundedExteriorPalette 3).get (ordinalExt 79)).order=11 := rfl
theorem knownExt80leading : ((boundedExteriorPalette 3).get (ordinalExt 80)).leading=0 := rfl
theorem knownExt80middle : ((boundedExteriorPalette 3).get (ordinalExt 80)).middle=0 := rfl
theorem knownExt80order : ((boundedExteriorPalette 3).get (ordinalExt 80)).order=12 := rfl
def ordinalH (i : Fin 68) : Fin (boundedOriginalPalette 3 .H).length := ⟨i.val,by
  rw [show (boundedOriginalPalette 3 .H).length=68 by decide +kernel]; exact i.isLt⟩
theorem sumOrdinalH {M : Type*} [AddCommMonoid M] (f : Fin (boundedOriginalPalette 3 .H).length → M) :
    (∑ i,f i)=(∑ i : Fin 68,f (ordinalH i)) := by
  apply Fintype.sum_equiv (finCongr (show (boundedOriginalPalette 3 .H).length=68 by decide +kernel))
  intro i; apply congrArg f; apply Fin.ext; rfl

theorem sumOriginalAtH (P : PackedInput 3) :
    (∑ i, P.nodeColumn (nodeKindOfIndex (0 : Fin 3)) i) =
      (∑ i, P.nodeColumn .H i) := rfl

theorem knownH0leading : ((boundedOriginalPalette 3 .H).get (ordinalH 0)).leading=21 := rfl
theorem knownH0middle : ((boundedOriginalPalette 3 .H).get (ordinalH 0)).middle=22 := rfl
theorem knownH0order : ((boundedOriginalPalette 3 .H).get (ordinalH 0)).order=-2 := rfl
theorem knownH1leading : ((boundedOriginalPalette 3 .H).get (ordinalH 1)).leading=23 := rfl
theorem knownH1middle : ((boundedOriginalPalette 3 .H).get (ordinalH 1)).middle=20 := rfl
theorem knownH1order : ((boundedOriginalPalette 3 .H).get (ordinalH 1)).order=-2 := rfl
theorem knownH2leading : ((boundedOriginalPalette 3 .H).get (ordinalH 2)).leading=25 := rfl
theorem knownH2middle : ((boundedOriginalPalette 3 .H).get (ordinalH 2)).middle=18 := rfl
theorem knownH2order : ((boundedOriginalPalette 3 .H).get (ordinalH 2)).order=-2 := rfl
theorem knownH3leading : ((boundedOriginalPalette 3 .H).get (ordinalH 3)).leading=27 := rfl
theorem knownH3middle : ((boundedOriginalPalette 3 .H).get (ordinalH 3)).middle=16 := rfl
theorem knownH3order : ((boundedOriginalPalette 3 .H).get (ordinalH 3)).order=-2 := rfl
theorem knownH4leading : ((boundedOriginalPalette 3 .H).get (ordinalH 4)).leading=29 := rfl
theorem knownH4middle : ((boundedOriginalPalette 3 .H).get (ordinalH 4)).middle=14 := rfl
theorem knownH4order : ((boundedOriginalPalette 3 .H).get (ordinalH 4)).order=-2 := rfl
theorem knownH5leading : ((boundedOriginalPalette 3 .H).get (ordinalH 5)).leading=31 := rfl
theorem knownH5middle : ((boundedOriginalPalette 3 .H).get (ordinalH 5)).middle=12 := rfl
theorem knownH5order : ((boundedOriginalPalette 3 .H).get (ordinalH 5)).order=-2 := rfl
theorem knownH6leading : ((boundedOriginalPalette 3 .H).get (ordinalH 6)).leading=33 := rfl
theorem knownH6middle : ((boundedOriginalPalette 3 .H).get (ordinalH 6)).middle=10 := rfl
theorem knownH6order : ((boundedOriginalPalette 3 .H).get (ordinalH 6)).order=-2 := rfl
theorem knownH7leading : ((boundedOriginalPalette 3 .H).get (ordinalH 7)).leading=35 := rfl
theorem knownH7middle : ((boundedOriginalPalette 3 .H).get (ordinalH 7)).middle=8 := rfl
theorem knownH7order : ((boundedOriginalPalette 3 .H).get (ordinalH 7)).order=-2 := rfl
theorem knownH8leading : ((boundedOriginalPalette 3 .H).get (ordinalH 8)).leading=37 := rfl
theorem knownH8middle : ((boundedOriginalPalette 3 .H).get (ordinalH 8)).middle=6 := rfl
theorem knownH8order : ((boundedOriginalPalette 3 .H).get (ordinalH 8)).order=-2 := rfl
theorem knownH9leading : ((boundedOriginalPalette 3 .H).get (ordinalH 9)).leading=39 := rfl
theorem knownH9middle : ((boundedOriginalPalette 3 .H).get (ordinalH 9)).middle=4 := rfl
theorem knownH9order : ((boundedOriginalPalette 3 .H).get (ordinalH 9)).order=-2 := rfl
theorem knownH10leading : ((boundedOriginalPalette 3 .H).get (ordinalH 10)).leading=41 := rfl
theorem knownH10middle : ((boundedOriginalPalette 3 .H).get (ordinalH 10)).middle=2 := rfl
theorem knownH10order : ((boundedOriginalPalette 3 .H).get (ordinalH 10)).order=-2 := rfl
theorem knownH11leading : ((boundedOriginalPalette 3 .H).get (ordinalH 11)).leading=43 := rfl
theorem knownH11middle : ((boundedOriginalPalette 3 .H).get (ordinalH 11)).middle=0 := rfl
theorem knownH11order : ((boundedOriginalPalette 3 .H).get (ordinalH 11)).order=-2 := rfl
theorem knownH12leading : ((boundedOriginalPalette 3 .H).get (ordinalH 12)).leading=20 := rfl
theorem knownH12middle : ((boundedOriginalPalette 3 .H).get (ordinalH 12)).middle=19 := rfl
theorem knownH12order : ((boundedOriginalPalette 3 .H).get (ordinalH 12)).order=-1 := rfl
theorem knownH13leading : ((boundedOriginalPalette 3 .H).get (ordinalH 13)).leading=22 := rfl
theorem knownH13middle : ((boundedOriginalPalette 3 .H).get (ordinalH 13)).middle=17 := rfl
theorem knownH13order : ((boundedOriginalPalette 3 .H).get (ordinalH 13)).order=-1 := rfl
theorem knownH14leading : ((boundedOriginalPalette 3 .H).get (ordinalH 14)).leading=24 := rfl
theorem knownH14middle : ((boundedOriginalPalette 3 .H).get (ordinalH 14)).middle=15 := rfl
theorem knownH14order : ((boundedOriginalPalette 3 .H).get (ordinalH 14)).order=-1 := rfl
theorem knownH15leading : ((boundedOriginalPalette 3 .H).get (ordinalH 15)).leading=26 := rfl
theorem knownH15middle : ((boundedOriginalPalette 3 .H).get (ordinalH 15)).middle=13 := rfl
theorem knownH15order : ((boundedOriginalPalette 3 .H).get (ordinalH 15)).order=-1 := rfl
theorem knownH16leading : ((boundedOriginalPalette 3 .H).get (ordinalH 16)).leading=28 := rfl
theorem knownH16middle : ((boundedOriginalPalette 3 .H).get (ordinalH 16)).middle=11 := rfl
theorem knownH16order : ((boundedOriginalPalette 3 .H).get (ordinalH 16)).order=-1 := rfl
theorem knownH17leading : ((boundedOriginalPalette 3 .H).get (ordinalH 17)).leading=30 := rfl
theorem knownH17middle : ((boundedOriginalPalette 3 .H).get (ordinalH 17)).middle=9 := rfl
theorem knownH17order : ((boundedOriginalPalette 3 .H).get (ordinalH 17)).order=-1 := rfl
theorem knownH18leading : ((boundedOriginalPalette 3 .H).get (ordinalH 18)).leading=32 := rfl
theorem knownH18middle : ((boundedOriginalPalette 3 .H).get (ordinalH 18)).middle=7 := rfl
theorem knownH18order : ((boundedOriginalPalette 3 .H).get (ordinalH 18)).order=-1 := rfl
theorem knownH19leading : ((boundedOriginalPalette 3 .H).get (ordinalH 19)).leading=34 := rfl
theorem knownH19middle : ((boundedOriginalPalette 3 .H).get (ordinalH 19)).middle=5 := rfl
theorem knownH19order : ((boundedOriginalPalette 3 .H).get (ordinalH 19)).order=-1 := rfl
theorem knownH20leading : ((boundedOriginalPalette 3 .H).get (ordinalH 20)).leading=36 := rfl
theorem knownH20middle : ((boundedOriginalPalette 3 .H).get (ordinalH 20)).middle=3 := rfl
theorem knownH20order : ((boundedOriginalPalette 3 .H).get (ordinalH 20)).order=-1 := rfl
theorem knownH21leading : ((boundedOriginalPalette 3 .H).get (ordinalH 21)).leading=38 := rfl
theorem knownH21middle : ((boundedOriginalPalette 3 .H).get (ordinalH 21)).middle=1 := rfl
theorem knownH21order : ((boundedOriginalPalette 3 .H).get (ordinalH 21)).order=-1 := rfl
theorem knownH22leading : ((boundedOriginalPalette 3 .H).get (ordinalH 22)).leading=17 := rfl
theorem knownH22middle : ((boundedOriginalPalette 3 .H).get (ordinalH 22)).middle=16 := rfl
theorem knownH22order : ((boundedOriginalPalette 3 .H).get (ordinalH 22)).order=0 := rfl
theorem knownH23leading : ((boundedOriginalPalette 3 .H).get (ordinalH 23)).leading=19 := rfl
theorem knownH23middle : ((boundedOriginalPalette 3 .H).get (ordinalH 23)).middle=14 := rfl
theorem knownH23order : ((boundedOriginalPalette 3 .H).get (ordinalH 23)).order=0 := rfl
theorem knownH24leading : ((boundedOriginalPalette 3 .H).get (ordinalH 24)).leading=21 := rfl
theorem knownH24middle : ((boundedOriginalPalette 3 .H).get (ordinalH 24)).middle=12 := rfl
theorem knownH24order : ((boundedOriginalPalette 3 .H).get (ordinalH 24)).order=0 := rfl
theorem knownH25leading : ((boundedOriginalPalette 3 .H).get (ordinalH 25)).leading=23 := rfl
theorem knownH25middle : ((boundedOriginalPalette 3 .H).get (ordinalH 25)).middle=10 := rfl
theorem knownH25order : ((boundedOriginalPalette 3 .H).get (ordinalH 25)).order=0 := rfl
theorem knownH26leading : ((boundedOriginalPalette 3 .H).get (ordinalH 26)).leading=25 := rfl
theorem knownH26middle : ((boundedOriginalPalette 3 .H).get (ordinalH 26)).middle=8 := rfl
theorem knownH26order : ((boundedOriginalPalette 3 .H).get (ordinalH 26)).order=0 := rfl
theorem knownH27leading : ((boundedOriginalPalette 3 .H).get (ordinalH 27)).leading=27 := rfl
theorem knownH27middle : ((boundedOriginalPalette 3 .H).get (ordinalH 27)).middle=6 := rfl
theorem knownH27order : ((boundedOriginalPalette 3 .H).get (ordinalH 27)).order=0 := rfl
theorem knownH28leading : ((boundedOriginalPalette 3 .H).get (ordinalH 28)).leading=29 := rfl
theorem knownH28middle : ((boundedOriginalPalette 3 .H).get (ordinalH 28)).middle=4 := rfl
theorem knownH28order : ((boundedOriginalPalette 3 .H).get (ordinalH 28)).order=0 := rfl
theorem knownH29leading : ((boundedOriginalPalette 3 .H).get (ordinalH 29)).leading=31 := rfl
theorem knownH29middle : ((boundedOriginalPalette 3 .H).get (ordinalH 29)).middle=2 := rfl
theorem knownH29order : ((boundedOriginalPalette 3 .H).get (ordinalH 29)).order=0 := rfl
theorem knownH30leading : ((boundedOriginalPalette 3 .H).get (ordinalH 30)).leading=33 := rfl
theorem knownH30middle : ((boundedOriginalPalette 3 .H).get (ordinalH 30)).middle=0 := rfl
theorem knownH30order : ((boundedOriginalPalette 3 .H).get (ordinalH 30)).order=0 := rfl
theorem knownH31leading : ((boundedOriginalPalette 3 .H).get (ordinalH 31)).leading=14 := rfl
theorem knownH31middle : ((boundedOriginalPalette 3 .H).get (ordinalH 31)).middle=15 := rfl
theorem knownH31order : ((boundedOriginalPalette 3 .H).get (ordinalH 31)).order=1 := rfl
theorem knownH32leading : ((boundedOriginalPalette 3 .H).get (ordinalH 32)).leading=16 := rfl
theorem knownH32middle : ((boundedOriginalPalette 3 .H).get (ordinalH 32)).middle=13 := rfl
theorem knownH32order : ((boundedOriginalPalette 3 .H).get (ordinalH 32)).order=1 := rfl
theorem knownH33leading : ((boundedOriginalPalette 3 .H).get (ordinalH 33)).leading=18 := rfl
theorem knownH33middle : ((boundedOriginalPalette 3 .H).get (ordinalH 33)).middle=11 := rfl
theorem knownH33order : ((boundedOriginalPalette 3 .H).get (ordinalH 33)).order=1 := rfl
theorem knownH34leading : ((boundedOriginalPalette 3 .H).get (ordinalH 34)).leading=20 := rfl
theorem knownH34middle : ((boundedOriginalPalette 3 .H).get (ordinalH 34)).middle=9 := rfl
theorem knownH34order : ((boundedOriginalPalette 3 .H).get (ordinalH 34)).order=1 := rfl
theorem knownH35leading : ((boundedOriginalPalette 3 .H).get (ordinalH 35)).leading=22 := rfl
theorem knownH35middle : ((boundedOriginalPalette 3 .H).get (ordinalH 35)).middle=7 := rfl
theorem knownH35order : ((boundedOriginalPalette 3 .H).get (ordinalH 35)).order=1 := rfl
theorem knownH36leading : ((boundedOriginalPalette 3 .H).get (ordinalH 36)).leading=24 := rfl
theorem knownH36middle : ((boundedOriginalPalette 3 .H).get (ordinalH 36)).middle=5 := rfl
theorem knownH36order : ((boundedOriginalPalette 3 .H).get (ordinalH 36)).order=1 := rfl
theorem knownH37leading : ((boundedOriginalPalette 3 .H).get (ordinalH 37)).leading=26 := rfl
theorem knownH37middle : ((boundedOriginalPalette 3 .H).get (ordinalH 37)).middle=3 := rfl
theorem knownH37order : ((boundedOriginalPalette 3 .H).get (ordinalH 37)).order=1 := rfl
theorem knownH38leading : ((boundedOriginalPalette 3 .H).get (ordinalH 38)).leading=28 := rfl
theorem knownH38middle : ((boundedOriginalPalette 3 .H).get (ordinalH 38)).middle=1 := rfl
theorem knownH38order : ((boundedOriginalPalette 3 .H).get (ordinalH 38)).order=1 := rfl
theorem knownH39leading : ((boundedOriginalPalette 3 .H).get (ordinalH 39)).leading=11 := rfl
theorem knownH39middle : ((boundedOriginalPalette 3 .H).get (ordinalH 39)).middle=12 := rfl
theorem knownH39order : ((boundedOriginalPalette 3 .H).get (ordinalH 39)).order=2 := rfl
theorem knownH40leading : ((boundedOriginalPalette 3 .H).get (ordinalH 40)).leading=13 := rfl
theorem knownH40middle : ((boundedOriginalPalette 3 .H).get (ordinalH 40)).middle=10 := rfl
theorem knownH40order : ((boundedOriginalPalette 3 .H).get (ordinalH 40)).order=2 := rfl
theorem knownH41leading : ((boundedOriginalPalette 3 .H).get (ordinalH 41)).leading=15 := rfl
theorem knownH41middle : ((boundedOriginalPalette 3 .H).get (ordinalH 41)).middle=8 := rfl
theorem knownH41order : ((boundedOriginalPalette 3 .H).get (ordinalH 41)).order=2 := rfl
theorem knownH42leading : ((boundedOriginalPalette 3 .H).get (ordinalH 42)).leading=17 := rfl
theorem knownH42middle : ((boundedOriginalPalette 3 .H).get (ordinalH 42)).middle=6 := rfl
theorem knownH42order : ((boundedOriginalPalette 3 .H).get (ordinalH 42)).order=2 := rfl
theorem knownH43leading : ((boundedOriginalPalette 3 .H).get (ordinalH 43)).leading=19 := rfl
theorem knownH43middle : ((boundedOriginalPalette 3 .H).get (ordinalH 43)).middle=4 := rfl
theorem knownH43order : ((boundedOriginalPalette 3 .H).get (ordinalH 43)).order=2 := rfl
theorem knownH44leading : ((boundedOriginalPalette 3 .H).get (ordinalH 44)).leading=21 := rfl
theorem knownH44middle : ((boundedOriginalPalette 3 .H).get (ordinalH 44)).middle=2 := rfl
theorem knownH44order : ((boundedOriginalPalette 3 .H).get (ordinalH 44)).order=2 := rfl
theorem knownH45leading : ((boundedOriginalPalette 3 .H).get (ordinalH 45)).leading=23 := rfl
theorem knownH45middle : ((boundedOriginalPalette 3 .H).get (ordinalH 45)).middle=0 := rfl
theorem knownH45order : ((boundedOriginalPalette 3 .H).get (ordinalH 45)).order=2 := rfl
theorem knownH46leading : ((boundedOriginalPalette 3 .H).get (ordinalH 46)).leading=10 := rfl
theorem knownH46middle : ((boundedOriginalPalette 3 .H).get (ordinalH 46)).middle=9 := rfl
theorem knownH46order : ((boundedOriginalPalette 3 .H).get (ordinalH 46)).order=3 := rfl
theorem knownH47leading : ((boundedOriginalPalette 3 .H).get (ordinalH 47)).leading=12 := rfl
theorem knownH47middle : ((boundedOriginalPalette 3 .H).get (ordinalH 47)).middle=7 := rfl
theorem knownH47order : ((boundedOriginalPalette 3 .H).get (ordinalH 47)).order=3 := rfl
theorem knownH48leading : ((boundedOriginalPalette 3 .H).get (ordinalH 48)).leading=14 := rfl
theorem knownH48middle : ((boundedOriginalPalette 3 .H).get (ordinalH 48)).middle=5 := rfl
theorem knownH48order : ((boundedOriginalPalette 3 .H).get (ordinalH 48)).order=3 := rfl
theorem knownH49leading : ((boundedOriginalPalette 3 .H).get (ordinalH 49)).leading=16 := rfl
theorem knownH49middle : ((boundedOriginalPalette 3 .H).get (ordinalH 49)).middle=3 := rfl
theorem knownH49order : ((boundedOriginalPalette 3 .H).get (ordinalH 49)).order=3 := rfl
theorem knownH50leading : ((boundedOriginalPalette 3 .H).get (ordinalH 50)).leading=18 := rfl
theorem knownH50middle : ((boundedOriginalPalette 3 .H).get (ordinalH 50)).middle=1 := rfl
theorem knownH50order : ((boundedOriginalPalette 3 .H).get (ordinalH 50)).order=3 := rfl
theorem knownH51leading : ((boundedOriginalPalette 3 .H).get (ordinalH 51)).leading=7 := rfl
theorem knownH51middle : ((boundedOriginalPalette 3 .H).get (ordinalH 51)).middle=6 := rfl
theorem knownH51order : ((boundedOriginalPalette 3 .H).get (ordinalH 51)).order=4 := rfl
theorem knownH52leading : ((boundedOriginalPalette 3 .H).get (ordinalH 52)).leading=9 := rfl
theorem knownH52middle : ((boundedOriginalPalette 3 .H).get (ordinalH 52)).middle=4 := rfl
theorem knownH52order : ((boundedOriginalPalette 3 .H).get (ordinalH 52)).order=4 := rfl
theorem knownH53leading : ((boundedOriginalPalette 3 .H).get (ordinalH 53)).leading=11 := rfl
theorem knownH53middle : ((boundedOriginalPalette 3 .H).get (ordinalH 53)).middle=2 := rfl
theorem knownH53order : ((boundedOriginalPalette 3 .H).get (ordinalH 53)).order=4 := rfl
theorem knownH54leading : ((boundedOriginalPalette 3 .H).get (ordinalH 54)).leading=13 := rfl
theorem knownH54middle : ((boundedOriginalPalette 3 .H).get (ordinalH 54)).middle=0 := rfl
theorem knownH54order : ((boundedOriginalPalette 3 .H).get (ordinalH 54)).order=4 := rfl
theorem knownH55leading : ((boundedOriginalPalette 3 .H).get (ordinalH 55)).leading=4 := rfl
theorem knownH55middle : ((boundedOriginalPalette 3 .H).get (ordinalH 55)).middle=5 := rfl
theorem knownH55order : ((boundedOriginalPalette 3 .H).get (ordinalH 55)).order=5 := rfl
theorem knownH56leading : ((boundedOriginalPalette 3 .H).get (ordinalH 56)).leading=6 := rfl
theorem knownH56middle : ((boundedOriginalPalette 3 .H).get (ordinalH 56)).middle=3 := rfl
theorem knownH56order : ((boundedOriginalPalette 3 .H).get (ordinalH 56)).order=5 := rfl
theorem knownH57leading : ((boundedOriginalPalette 3 .H).get (ordinalH 57)).leading=8 := rfl
theorem knownH57middle : ((boundedOriginalPalette 3 .H).get (ordinalH 57)).middle=1 := rfl
theorem knownH57order : ((boundedOriginalPalette 3 .H).get (ordinalH 57)).order=5 := rfl
theorem knownH58leading : ((boundedOriginalPalette 3 .H).get (ordinalH 58)).leading=1 := rfl
theorem knownH58middle : ((boundedOriginalPalette 3 .H).get (ordinalH 58)).middle=2 := rfl
theorem knownH58order : ((boundedOriginalPalette 3 .H).get (ordinalH 58)).order=6 := rfl
theorem knownH59leading : ((boundedOriginalPalette 3 .H).get (ordinalH 59)).leading=3 := rfl
theorem knownH59middle : ((boundedOriginalPalette 3 .H).get (ordinalH 59)).middle=0 := rfl
theorem knownH59order : ((boundedOriginalPalette 3 .H).get (ordinalH 59)).order=6 := rfl
theorem knownH60leading : ((boundedOriginalPalette 3 .H).get (ordinalH 60)).leading=0 := rfl
theorem knownH60middle : ((boundedOriginalPalette 3 .H).get (ordinalH 60)).middle=1 := rfl
theorem knownH60order : ((boundedOriginalPalette 3 .H).get (ordinalH 60)).order=7 := rfl
theorem knownH61leading : ((boundedOriginalPalette 3 .H).get (ordinalH 61)).leading=1 := rfl
theorem knownH61middle : ((boundedOriginalPalette 3 .H).get (ordinalH 61)).middle=0 := rfl
theorem knownH61order : ((boundedOriginalPalette 3 .H).get (ordinalH 61)).order=8 := rfl
theorem knownH62leading : ((boundedOriginalPalette 3 .H).get (ordinalH 62)).leading=0 := rfl
theorem knownH62middle : ((boundedOriginalPalette 3 .H).get (ordinalH 62)).middle=1 := rfl
theorem knownH62order : ((boundedOriginalPalette 3 .H).get (ordinalH 62)).order=9 := rfl
theorem knownH63leading : ((boundedOriginalPalette 3 .H).get (ordinalH 63)).leading=47 := rfl
theorem knownH63middle : ((boundedOriginalPalette 3 .H).get (ordinalH 63)).middle=0 := rfl
theorem knownH63order : ((boundedOriginalPalette 3 .H).get (ordinalH 63)).order=9 := rfl
theorem knownH64leading : ((boundedOriginalPalette 3 .H).get (ordinalH 64)).leading=1 := rfl
theorem knownH64middle : ((boundedOriginalPalette 3 .H).get (ordinalH 64)).middle=0 := rfl
theorem knownH64order : ((boundedOriginalPalette 3 .H).get (ordinalH 64)).order=10 := rfl
theorem knownH65leading : ((boundedOriginalPalette 3 .H).get (ordinalH 65)).leading=0 := rfl
theorem knownH65middle : ((boundedOriginalPalette 3 .H).get (ordinalH 65)).middle=1 := rfl
theorem knownH65order : ((boundedOriginalPalette 3 .H).get (ordinalH 65)).order=11 := rfl
theorem knownH66leading : ((boundedOriginalPalette 3 .H).get (ordinalH 66)).leading=43 := rfl
theorem knownH66middle : ((boundedOriginalPalette 3 .H).get (ordinalH 66)).middle=0 := rfl
theorem knownH66order : ((boundedOriginalPalette 3 .H).get (ordinalH 66)).order=11 := rfl
theorem knownH67leading : ((boundedOriginalPalette 3 .H).get (ordinalH 67)).leading=1 := rfl
theorem knownH67middle : ((boundedOriginalPalette 3 .H).get (ordinalH 67)).middle=0 := rfl
theorem knownH67order : ((boundedOriginalPalette 3 .H).get (ordinalH 67)).order=12 := rfl
def ordinalT (i : Fin 72) : Fin (boundedOriginalPalette 3 .T).length := ⟨i.val,by
  rw [show (boundedOriginalPalette 3 .T).length=72 by decide +kernel]; exact i.isLt⟩
theorem sumOrdinalT {M : Type*} [AddCommMonoid M] (f : Fin (boundedOriginalPalette 3 .T).length → M) :
    (∑ i,f i)=(∑ i : Fin 72,f (ordinalT i)) := by
  apply Fintype.sum_equiv (finCongr (show (boundedOriginalPalette 3 .T).length=72 by decide +kernel))
  intro i; apply congrArg f; apply Fin.ext; rfl

theorem sumOriginalAtT (P : PackedInput 3) :
    (∑ i, P.nodeColumn (nodeKindOfIndex (1 : Fin 3)) i) =
      (∑ i, P.nodeColumn .T i) := rfl

theorem knownT0leading : ((boundedOriginalPalette 3 .T).get (ordinalT 0)).leading=24 := rfl
theorem knownT0middle : ((boundedOriginalPalette 3 .T).get (ordinalT 0)).middle=21 := rfl
theorem knownT0order : ((boundedOriginalPalette 3 .T).get (ordinalT 0)).order=-3 := rfl
theorem knownT1leading : ((boundedOriginalPalette 3 .T).get (ordinalT 1)).leading=26 := rfl
theorem knownT1middle : ((boundedOriginalPalette 3 .T).get (ordinalT 1)).middle=19 := rfl
theorem knownT1order : ((boundedOriginalPalette 3 .T).get (ordinalT 1)).order=-3 := rfl
theorem knownT2leading : ((boundedOriginalPalette 3 .T).get (ordinalT 2)).leading=28 := rfl
theorem knownT2middle : ((boundedOriginalPalette 3 .T).get (ordinalT 2)).middle=17 := rfl
theorem knownT2order : ((boundedOriginalPalette 3 .T).get (ordinalT 2)).order=-3 := rfl
theorem knownT3leading : ((boundedOriginalPalette 3 .T).get (ordinalT 3)).leading=30 := rfl
theorem knownT3middle : ((boundedOriginalPalette 3 .T).get (ordinalT 3)).middle=15 := rfl
theorem knownT3order : ((boundedOriginalPalette 3 .T).get (ordinalT 3)).order=-3 := rfl
theorem knownT4leading : ((boundedOriginalPalette 3 .T).get (ordinalT 4)).leading=32 := rfl
theorem knownT4middle : ((boundedOriginalPalette 3 .T).get (ordinalT 4)).middle=13 := rfl
theorem knownT4order : ((boundedOriginalPalette 3 .T).get (ordinalT 4)).order=-3 := rfl
theorem knownT5leading : ((boundedOriginalPalette 3 .T).get (ordinalT 5)).leading=34 := rfl
theorem knownT5middle : ((boundedOriginalPalette 3 .T).get (ordinalT 5)).middle=11 := rfl
theorem knownT5order : ((boundedOriginalPalette 3 .T).get (ordinalT 5)).order=-3 := rfl
theorem knownT6leading : ((boundedOriginalPalette 3 .T).get (ordinalT 6)).leading=36 := rfl
theorem knownT6middle : ((boundedOriginalPalette 3 .T).get (ordinalT 6)).middle=9 := rfl
theorem knownT6order : ((boundedOriginalPalette 3 .T).get (ordinalT 6)).order=-3 := rfl
theorem knownT7leading : ((boundedOriginalPalette 3 .T).get (ordinalT 7)).leading=38 := rfl
theorem knownT7middle : ((boundedOriginalPalette 3 .T).get (ordinalT 7)).middle=7 := rfl
theorem knownT7order : ((boundedOriginalPalette 3 .T).get (ordinalT 7)).order=-3 := rfl
theorem knownT8leading : ((boundedOriginalPalette 3 .T).get (ordinalT 8)).leading=40 := rfl
theorem knownT8middle : ((boundedOriginalPalette 3 .T).get (ordinalT 8)).middle=5 := rfl
theorem knownT8order : ((boundedOriginalPalette 3 .T).get (ordinalT 8)).order=-3 := rfl
theorem knownT9leading : ((boundedOriginalPalette 3 .T).get (ordinalT 9)).leading=42 := rfl
theorem knownT9middle : ((boundedOriginalPalette 3 .T).get (ordinalT 9)).middle=3 := rfl
theorem knownT9order : ((boundedOriginalPalette 3 .T).get (ordinalT 9)).order=-3 := rfl
theorem knownT10leading : ((boundedOriginalPalette 3 .T).get (ordinalT 10)).leading=44 := rfl
theorem knownT10middle : ((boundedOriginalPalette 3 .T).get (ordinalT 10)).middle=1 := rfl
theorem knownT10order : ((boundedOriginalPalette 3 .T).get (ordinalT 10)).order=-3 := rfl
theorem knownT11leading : ((boundedOriginalPalette 3 .T).get (ordinalT 11)).leading=46 := rfl
theorem knownT11middle : ((boundedOriginalPalette 3 .T).get (ordinalT 11)).middle=-1 := rfl
theorem knownT11order : ((boundedOriginalPalette 3 .T).get (ordinalT 11)).order=-3 := rfl
theorem knownT12leading : ((boundedOriginalPalette 3 .T).get (ordinalT 12)).leading=21 := rfl
theorem knownT12middle : ((boundedOriginalPalette 3 .T).get (ordinalT 12)).middle=18 := rfl
theorem knownT12order : ((boundedOriginalPalette 3 .T).get (ordinalT 12)).order=-2 := rfl
theorem knownT13leading : ((boundedOriginalPalette 3 .T).get (ordinalT 13)).leading=23 := rfl
theorem knownT13middle : ((boundedOriginalPalette 3 .T).get (ordinalT 13)).middle=16 := rfl
theorem knownT13order : ((boundedOriginalPalette 3 .T).get (ordinalT 13)).order=-2 := rfl
theorem knownT14leading : ((boundedOriginalPalette 3 .T).get (ordinalT 14)).leading=25 := rfl
theorem knownT14middle : ((boundedOriginalPalette 3 .T).get (ordinalT 14)).middle=14 := rfl
theorem knownT14order : ((boundedOriginalPalette 3 .T).get (ordinalT 14)).order=-2 := rfl
theorem knownT15leading : ((boundedOriginalPalette 3 .T).get (ordinalT 15)).leading=27 := rfl
theorem knownT15middle : ((boundedOriginalPalette 3 .T).get (ordinalT 15)).middle=12 := rfl
theorem knownT15order : ((boundedOriginalPalette 3 .T).get (ordinalT 15)).order=-2 := rfl
theorem knownT16leading : ((boundedOriginalPalette 3 .T).get (ordinalT 16)).leading=29 := rfl
theorem knownT16middle : ((boundedOriginalPalette 3 .T).get (ordinalT 16)).middle=10 := rfl
theorem knownT16order : ((boundedOriginalPalette 3 .T).get (ordinalT 16)).order=-2 := rfl
theorem knownT17leading : ((boundedOriginalPalette 3 .T).get (ordinalT 17)).leading=31 := rfl
theorem knownT17middle : ((boundedOriginalPalette 3 .T).get (ordinalT 17)).middle=8 := rfl
theorem knownT17order : ((boundedOriginalPalette 3 .T).get (ordinalT 17)).order=-2 := rfl
theorem knownT18leading : ((boundedOriginalPalette 3 .T).get (ordinalT 18)).leading=33 := rfl
theorem knownT18middle : ((boundedOriginalPalette 3 .T).get (ordinalT 18)).middle=6 := rfl
theorem knownT18order : ((boundedOriginalPalette 3 .T).get (ordinalT 18)).order=-2 := rfl
theorem knownT19leading : ((boundedOriginalPalette 3 .T).get (ordinalT 19)).leading=35 := rfl
theorem knownT19middle : ((boundedOriginalPalette 3 .T).get (ordinalT 19)).middle=4 := rfl
theorem knownT19order : ((boundedOriginalPalette 3 .T).get (ordinalT 19)).order=-2 := rfl
theorem knownT20leading : ((boundedOriginalPalette 3 .T).get (ordinalT 20)).leading=37 := rfl
theorem knownT20middle : ((boundedOriginalPalette 3 .T).get (ordinalT 20)).middle=2 := rfl
theorem knownT20order : ((boundedOriginalPalette 3 .T).get (ordinalT 20)).order=-2 := rfl
theorem knownT21leading : ((boundedOriginalPalette 3 .T).get (ordinalT 21)).leading=39 := rfl
theorem knownT21middle : ((boundedOriginalPalette 3 .T).get (ordinalT 21)).middle=0 := rfl
theorem knownT21order : ((boundedOriginalPalette 3 .T).get (ordinalT 21)).order=-2 := rfl
theorem knownT22leading : ((boundedOriginalPalette 3 .T).get (ordinalT 22)).leading=18 := rfl
theorem knownT22middle : ((boundedOriginalPalette 3 .T).get (ordinalT 22)).middle=17 := rfl
theorem knownT22order : ((boundedOriginalPalette 3 .T).get (ordinalT 22)).order=-1 := rfl
theorem knownT23leading : ((boundedOriginalPalette 3 .T).get (ordinalT 23)).leading=20 := rfl
theorem knownT23middle : ((boundedOriginalPalette 3 .T).get (ordinalT 23)).middle=15 := rfl
theorem knownT23order : ((boundedOriginalPalette 3 .T).get (ordinalT 23)).order=-1 := rfl
theorem knownT24leading : ((boundedOriginalPalette 3 .T).get (ordinalT 24)).leading=22 := rfl
theorem knownT24middle : ((boundedOriginalPalette 3 .T).get (ordinalT 24)).middle=13 := rfl
theorem knownT24order : ((boundedOriginalPalette 3 .T).get (ordinalT 24)).order=-1 := rfl
theorem knownT25leading : ((boundedOriginalPalette 3 .T).get (ordinalT 25)).leading=24 := rfl
theorem knownT25middle : ((boundedOriginalPalette 3 .T).get (ordinalT 25)).middle=11 := rfl
theorem knownT25order : ((boundedOriginalPalette 3 .T).get (ordinalT 25)).order=-1 := rfl
theorem knownT26leading : ((boundedOriginalPalette 3 .T).get (ordinalT 26)).leading=26 := rfl
theorem knownT26middle : ((boundedOriginalPalette 3 .T).get (ordinalT 26)).middle=9 := rfl
theorem knownT26order : ((boundedOriginalPalette 3 .T).get (ordinalT 26)).order=-1 := rfl
theorem knownT27leading : ((boundedOriginalPalette 3 .T).get (ordinalT 27)).leading=28 := rfl
theorem knownT27middle : ((boundedOriginalPalette 3 .T).get (ordinalT 27)).middle=7 := rfl
theorem knownT27order : ((boundedOriginalPalette 3 .T).get (ordinalT 27)).order=-1 := rfl
theorem knownT28leading : ((boundedOriginalPalette 3 .T).get (ordinalT 28)).leading=30 := rfl
theorem knownT28middle : ((boundedOriginalPalette 3 .T).get (ordinalT 28)).middle=5 := rfl
theorem knownT28order : ((boundedOriginalPalette 3 .T).get (ordinalT 28)).order=-1 := rfl
theorem knownT29leading : ((boundedOriginalPalette 3 .T).get (ordinalT 29)).leading=32 := rfl
theorem knownT29middle : ((boundedOriginalPalette 3 .T).get (ordinalT 29)).middle=3 := rfl
theorem knownT29order : ((boundedOriginalPalette 3 .T).get (ordinalT 29)).order=-1 := rfl
theorem knownT30leading : ((boundedOriginalPalette 3 .T).get (ordinalT 30)).leading=34 := rfl
theorem knownT30middle : ((boundedOriginalPalette 3 .T).get (ordinalT 30)).middle=1 := rfl
theorem knownT30order : ((boundedOriginalPalette 3 .T).get (ordinalT 30)).order=-1 := rfl
theorem knownT31leading : ((boundedOriginalPalette 3 .T).get (ordinalT 31)).leading=36 := rfl
theorem knownT31middle : ((boundedOriginalPalette 3 .T).get (ordinalT 31)).middle=-1 := rfl
theorem knownT31order : ((boundedOriginalPalette 3 .T).get (ordinalT 31)).order=-1 := rfl
theorem knownT32leading : ((boundedOriginalPalette 3 .T).get (ordinalT 32)).leading=15 := rfl
theorem knownT32middle : ((boundedOriginalPalette 3 .T).get (ordinalT 32)).middle=14 := rfl
theorem knownT32order : ((boundedOriginalPalette 3 .T).get (ordinalT 32)).order=0 := rfl
theorem knownT33leading : ((boundedOriginalPalette 3 .T).get (ordinalT 33)).leading=17 := rfl
theorem knownT33middle : ((boundedOriginalPalette 3 .T).get (ordinalT 33)).middle=12 := rfl
theorem knownT33order : ((boundedOriginalPalette 3 .T).get (ordinalT 33)).order=0 := rfl
theorem knownT34leading : ((boundedOriginalPalette 3 .T).get (ordinalT 34)).leading=19 := rfl
theorem knownT34middle : ((boundedOriginalPalette 3 .T).get (ordinalT 34)).middle=10 := rfl
theorem knownT34order : ((boundedOriginalPalette 3 .T).get (ordinalT 34)).order=0 := rfl
theorem knownT35leading : ((boundedOriginalPalette 3 .T).get (ordinalT 35)).leading=21 := rfl
theorem knownT35middle : ((boundedOriginalPalette 3 .T).get (ordinalT 35)).middle=8 := rfl
theorem knownT35order : ((boundedOriginalPalette 3 .T).get (ordinalT 35)).order=0 := rfl
theorem knownT36leading : ((boundedOriginalPalette 3 .T).get (ordinalT 36)).leading=23 := rfl
theorem knownT36middle : ((boundedOriginalPalette 3 .T).get (ordinalT 36)).middle=6 := rfl
theorem knownT36order : ((boundedOriginalPalette 3 .T).get (ordinalT 36)).order=0 := rfl
theorem knownT37leading : ((boundedOriginalPalette 3 .T).get (ordinalT 37)).leading=25 := rfl
theorem knownT37middle : ((boundedOriginalPalette 3 .T).get (ordinalT 37)).middle=4 := rfl
theorem knownT37order : ((boundedOriginalPalette 3 .T).get (ordinalT 37)).order=0 := rfl
theorem knownT38leading : ((boundedOriginalPalette 3 .T).get (ordinalT 38)).leading=27 := rfl
theorem knownT38middle : ((boundedOriginalPalette 3 .T).get (ordinalT 38)).middle=2 := rfl
theorem knownT38order : ((boundedOriginalPalette 3 .T).get (ordinalT 38)).order=0 := rfl
theorem knownT39leading : ((boundedOriginalPalette 3 .T).get (ordinalT 39)).leading=29 := rfl
theorem knownT39middle : ((boundedOriginalPalette 3 .T).get (ordinalT 39)).middle=0 := rfl
theorem knownT39order : ((boundedOriginalPalette 3 .T).get (ordinalT 39)).order=0 := rfl
theorem knownT40leading : ((boundedOriginalPalette 3 .T).get (ordinalT 40)).leading=14 := rfl
theorem knownT40middle : ((boundedOriginalPalette 3 .T).get (ordinalT 40)).middle=11 := rfl
theorem knownT40order : ((boundedOriginalPalette 3 .T).get (ordinalT 40)).order=1 := rfl
theorem knownT41leading : ((boundedOriginalPalette 3 .T).get (ordinalT 41)).leading=16 := rfl
theorem knownT41middle : ((boundedOriginalPalette 3 .T).get (ordinalT 41)).middle=9 := rfl
theorem knownT41order : ((boundedOriginalPalette 3 .T).get (ordinalT 41)).order=1 := rfl
theorem knownT42leading : ((boundedOriginalPalette 3 .T).get (ordinalT 42)).leading=18 := rfl
theorem knownT42middle : ((boundedOriginalPalette 3 .T).get (ordinalT 42)).middle=7 := rfl
theorem knownT42order : ((boundedOriginalPalette 3 .T).get (ordinalT 42)).order=1 := rfl
theorem knownT43leading : ((boundedOriginalPalette 3 .T).get (ordinalT 43)).leading=20 := rfl
theorem knownT43middle : ((boundedOriginalPalette 3 .T).get (ordinalT 43)).middle=5 := rfl
theorem knownT43order : ((boundedOriginalPalette 3 .T).get (ordinalT 43)).order=1 := rfl
theorem knownT44leading : ((boundedOriginalPalette 3 .T).get (ordinalT 44)).leading=22 := rfl
theorem knownT44middle : ((boundedOriginalPalette 3 .T).get (ordinalT 44)).middle=3 := rfl
theorem knownT44order : ((boundedOriginalPalette 3 .T).get (ordinalT 44)).order=1 := rfl
theorem knownT45leading : ((boundedOriginalPalette 3 .T).get (ordinalT 45)).leading=24 := rfl
theorem knownT45middle : ((boundedOriginalPalette 3 .T).get (ordinalT 45)).middle=1 := rfl
theorem knownT45order : ((boundedOriginalPalette 3 .T).get (ordinalT 45)).order=1 := rfl
theorem knownT46leading : ((boundedOriginalPalette 3 .T).get (ordinalT 46)).leading=26 := rfl
theorem knownT46middle : ((boundedOriginalPalette 3 .T).get (ordinalT 46)).middle=-1 := rfl
theorem knownT46order : ((boundedOriginalPalette 3 .T).get (ordinalT 46)).order=1 := rfl
theorem knownT47leading : ((boundedOriginalPalette 3 .T).get (ordinalT 47)).leading=11 := rfl
theorem knownT47middle : ((boundedOriginalPalette 3 .T).get (ordinalT 47)).middle=8 := rfl
theorem knownT47order : ((boundedOriginalPalette 3 .T).get (ordinalT 47)).order=2 := rfl
theorem knownT48leading : ((boundedOriginalPalette 3 .T).get (ordinalT 48)).leading=13 := rfl
theorem knownT48middle : ((boundedOriginalPalette 3 .T).get (ordinalT 48)).middle=6 := rfl
theorem knownT48order : ((boundedOriginalPalette 3 .T).get (ordinalT 48)).order=2 := rfl
theorem knownT49leading : ((boundedOriginalPalette 3 .T).get (ordinalT 49)).leading=15 := rfl
theorem knownT49middle : ((boundedOriginalPalette 3 .T).get (ordinalT 49)).middle=4 := rfl
theorem knownT49order : ((boundedOriginalPalette 3 .T).get (ordinalT 49)).order=2 := rfl
theorem knownT50leading : ((boundedOriginalPalette 3 .T).get (ordinalT 50)).leading=17 := rfl
theorem knownT50middle : ((boundedOriginalPalette 3 .T).get (ordinalT 50)).middle=2 := rfl
theorem knownT50order : ((boundedOriginalPalette 3 .T).get (ordinalT 50)).order=2 := rfl
theorem knownT51leading : ((boundedOriginalPalette 3 .T).get (ordinalT 51)).leading=19 := rfl
theorem knownT51middle : ((boundedOriginalPalette 3 .T).get (ordinalT 51)).middle=0 := rfl
theorem knownT51order : ((boundedOriginalPalette 3 .T).get (ordinalT 51)).order=2 := rfl
theorem knownT52leading : ((boundedOriginalPalette 3 .T).get (ordinalT 52)).leading=8 := rfl
theorem knownT52middle : ((boundedOriginalPalette 3 .T).get (ordinalT 52)).middle=7 := rfl
theorem knownT52order : ((boundedOriginalPalette 3 .T).get (ordinalT 52)).order=3 := rfl
theorem knownT53leading : ((boundedOriginalPalette 3 .T).get (ordinalT 53)).leading=10 := rfl
theorem knownT53middle : ((boundedOriginalPalette 3 .T).get (ordinalT 53)).middle=5 := rfl
theorem knownT53order : ((boundedOriginalPalette 3 .T).get (ordinalT 53)).order=3 := rfl
theorem knownT54leading : ((boundedOriginalPalette 3 .T).get (ordinalT 54)).leading=12 := rfl
theorem knownT54middle : ((boundedOriginalPalette 3 .T).get (ordinalT 54)).middle=3 := rfl
theorem knownT54order : ((boundedOriginalPalette 3 .T).get (ordinalT 54)).order=3 := rfl
theorem knownT55leading : ((boundedOriginalPalette 3 .T).get (ordinalT 55)).leading=14 := rfl
theorem knownT55middle : ((boundedOriginalPalette 3 .T).get (ordinalT 55)).middle=1 := rfl
theorem knownT55order : ((boundedOriginalPalette 3 .T).get (ordinalT 55)).order=3 := rfl
theorem knownT56leading : ((boundedOriginalPalette 3 .T).get (ordinalT 56)).leading=16 := rfl
theorem knownT56middle : ((boundedOriginalPalette 3 .T).get (ordinalT 56)).middle=-1 := rfl
theorem knownT56order : ((boundedOriginalPalette 3 .T).get (ordinalT 56)).order=3 := rfl
theorem knownT57leading : ((boundedOriginalPalette 3 .T).get (ordinalT 57)).leading=5 := rfl
theorem knownT57middle : ((boundedOriginalPalette 3 .T).get (ordinalT 57)).middle=4 := rfl
theorem knownT57order : ((boundedOriginalPalette 3 .T).get (ordinalT 57)).order=4 := rfl
theorem knownT58leading : ((boundedOriginalPalette 3 .T).get (ordinalT 58)).leading=7 := rfl
theorem knownT58middle : ((boundedOriginalPalette 3 .T).get (ordinalT 58)).middle=2 := rfl
theorem knownT58order : ((boundedOriginalPalette 3 .T).get (ordinalT 58)).order=4 := rfl
theorem knownT59leading : ((boundedOriginalPalette 3 .T).get (ordinalT 59)).leading=9 := rfl
theorem knownT59middle : ((boundedOriginalPalette 3 .T).get (ordinalT 59)).middle=0 := rfl
theorem knownT59order : ((boundedOriginalPalette 3 .T).get (ordinalT 59)).order=4 := rfl
theorem knownT60leading : ((boundedOriginalPalette 3 .T).get (ordinalT 60)).leading=4 := rfl
theorem knownT60middle : ((boundedOriginalPalette 3 .T).get (ordinalT 60)).middle=1 := rfl
theorem knownT60order : ((boundedOriginalPalette 3 .T).get (ordinalT 60)).order=5 := rfl
theorem knownT61leading : ((boundedOriginalPalette 3 .T).get (ordinalT 61)).leading=6 := rfl
theorem knownT61middle : ((boundedOriginalPalette 3 .T).get (ordinalT 61)).middle=-1 := rfl
theorem knownT61order : ((boundedOriginalPalette 3 .T).get (ordinalT 61)).order=5 := rfl
theorem knownT62leading : ((boundedOriginalPalette 3 .T).get (ordinalT 62)).leading=1 := rfl
theorem knownT62middle : ((boundedOriginalPalette 3 .T).get (ordinalT 62)).middle=0 := rfl
theorem knownT62order : ((boundedOriginalPalette 3 .T).get (ordinalT 62)).order=6 := rfl
theorem knownT63leading : ((boundedOriginalPalette 3 .T).get (ordinalT 63)).leading=0 := rfl
theorem knownT63middle : ((boundedOriginalPalette 3 .T).get (ordinalT 63)).middle=-1 := rfl
theorem knownT63order : ((boundedOriginalPalette 3 .T).get (ordinalT 63)).order=7 := rfl
theorem knownT64leading : ((boundedOriginalPalette 3 .T).get (ordinalT 64)).leading=1 := rfl
theorem knownT64middle : ((boundedOriginalPalette 3 .T).get (ordinalT 64)).middle=0 := rfl
theorem knownT64order : ((boundedOriginalPalette 3 .T).get (ordinalT 64)).order=8 := rfl
theorem knownT65leading : ((boundedOriginalPalette 3 .T).get (ordinalT 65)).leading=48 := rfl
theorem knownT65middle : ((boundedOriginalPalette 3 .T).get (ordinalT 65)).middle=-1 := rfl
theorem knownT65order : ((boundedOriginalPalette 3 .T).get (ordinalT 65)).order=8 := rfl
theorem knownT66leading : ((boundedOriginalPalette 3 .T).get (ordinalT 66)).leading=0 := rfl
theorem knownT66middle : ((boundedOriginalPalette 3 .T).get (ordinalT 66)).middle=-1 := rfl
theorem knownT66order : ((boundedOriginalPalette 3 .T).get (ordinalT 66)).order=9 := rfl
theorem knownT67leading : ((boundedOriginalPalette 3 .T).get (ordinalT 67)).leading=1 := rfl
theorem knownT67middle : ((boundedOriginalPalette 3 .T).get (ordinalT 67)).middle=0 := rfl
theorem knownT67order : ((boundedOriginalPalette 3 .T).get (ordinalT 67)).order=10 := rfl
theorem knownT68leading : ((boundedOriginalPalette 3 .T).get (ordinalT 68)).leading=44 := rfl
theorem knownT68middle : ((boundedOriginalPalette 3 .T).get (ordinalT 68)).middle=-1 := rfl
theorem knownT68order : ((boundedOriginalPalette 3 .T).get (ordinalT 68)).order=10 := rfl
theorem knownT69leading : ((boundedOriginalPalette 3 .T).get (ordinalT 69)).leading=0 := rfl
theorem knownT69middle : ((boundedOriginalPalette 3 .T).get (ordinalT 69)).middle=-1 := rfl
theorem knownT69order : ((boundedOriginalPalette 3 .T).get (ordinalT 69)).order=11 := rfl
theorem knownT70leading : ((boundedOriginalPalette 3 .T).get (ordinalT 70)).leading=1 := rfl
theorem knownT70middle : ((boundedOriginalPalette 3 .T).get (ordinalT 70)).middle=0 := rfl
theorem knownT70order : ((boundedOriginalPalette 3 .T).get (ordinalT 70)).order=12 := rfl
theorem knownT71leading : ((boundedOriginalPalette 3 .T).get (ordinalT 71)).leading=40 := rfl
theorem knownT71middle : ((boundedOriginalPalette 3 .T).get (ordinalT 71)).middle=-1 := rfl
theorem knownT71order : ((boundedOriginalPalette 3 .T).get (ordinalT 71)).order=12 := rfl
def ordinalB (i : Fin 70) : Fin (boundedOriginalPalette 3 .B).length := ⟨i.val,by
  rw [show (boundedOriginalPalette 3 .B).length=70 by decide +kernel]; exact i.isLt⟩
theorem sumOrdinalB {M : Type*} [AddCommMonoid M] (f : Fin (boundedOriginalPalette 3 .B).length → M) :
    (∑ i,f i)=(∑ i : Fin 70,f (ordinalB i)) := by
  apply Fintype.sum_equiv (finCongr (show (boundedOriginalPalette 3 .B).length=70 by decide +kernel))
  intro i; apply congrArg f; apply Fin.ext; rfl

theorem sumOriginalAtB (P : PackedInput 3) :
    (∑ i, P.nodeColumn (nodeKindOfIndex (2 : Fin 3)) i) =
      (∑ i, P.nodeColumn .B i) := rfl

theorem knownB0leading : ((boundedOriginalPalette 3 .B).get (ordinalB 0)).leading=22 := rfl
theorem knownB0middle : ((boundedOriginalPalette 3 .B).get (ordinalB 0)).middle=21 := rfl
theorem knownB0order : ((boundedOriginalPalette 3 .B).get (ordinalB 0)).order=-3 := rfl
theorem knownB1leading : ((boundedOriginalPalette 3 .B).get (ordinalB 1)).leading=24 := rfl
theorem knownB1middle : ((boundedOriginalPalette 3 .B).get (ordinalB 1)).middle=19 := rfl
theorem knownB1order : ((boundedOriginalPalette 3 .B).get (ordinalB 1)).order=-3 := rfl
theorem knownB2leading : ((boundedOriginalPalette 3 .B).get (ordinalB 2)).leading=26 := rfl
theorem knownB2middle : ((boundedOriginalPalette 3 .B).get (ordinalB 2)).middle=17 := rfl
theorem knownB2order : ((boundedOriginalPalette 3 .B).get (ordinalB 2)).order=-3 := rfl
theorem knownB3leading : ((boundedOriginalPalette 3 .B).get (ordinalB 3)).leading=28 := rfl
theorem knownB3middle : ((boundedOriginalPalette 3 .B).get (ordinalB 3)).middle=15 := rfl
theorem knownB3order : ((boundedOriginalPalette 3 .B).get (ordinalB 3)).order=-3 := rfl
theorem knownB4leading : ((boundedOriginalPalette 3 .B).get (ordinalB 4)).leading=30 := rfl
theorem knownB4middle : ((boundedOriginalPalette 3 .B).get (ordinalB 4)).middle=13 := rfl
theorem knownB4order : ((boundedOriginalPalette 3 .B).get (ordinalB 4)).order=-3 := rfl
theorem knownB5leading : ((boundedOriginalPalette 3 .B).get (ordinalB 5)).leading=32 := rfl
theorem knownB5middle : ((boundedOriginalPalette 3 .B).get (ordinalB 5)).middle=11 := rfl
theorem knownB5order : ((boundedOriginalPalette 3 .B).get (ordinalB 5)).order=-3 := rfl
theorem knownB6leading : ((boundedOriginalPalette 3 .B).get (ordinalB 6)).leading=34 := rfl
theorem knownB6middle : ((boundedOriginalPalette 3 .B).get (ordinalB 6)).middle=9 := rfl
theorem knownB6order : ((boundedOriginalPalette 3 .B).get (ordinalB 6)).order=-3 := rfl
theorem knownB7leading : ((boundedOriginalPalette 3 .B).get (ordinalB 7)).leading=36 := rfl
theorem knownB7middle : ((boundedOriginalPalette 3 .B).get (ordinalB 7)).middle=7 := rfl
theorem knownB7order : ((boundedOriginalPalette 3 .B).get (ordinalB 7)).order=-3 := rfl
theorem knownB8leading : ((boundedOriginalPalette 3 .B).get (ordinalB 8)).leading=38 := rfl
theorem knownB8middle : ((boundedOriginalPalette 3 .B).get (ordinalB 8)).middle=5 := rfl
theorem knownB8order : ((boundedOriginalPalette 3 .B).get (ordinalB 8)).order=-3 := rfl
theorem knownB9leading : ((boundedOriginalPalette 3 .B).get (ordinalB 9)).leading=40 := rfl
theorem knownB9middle : ((boundedOriginalPalette 3 .B).get (ordinalB 9)).middle=3 := rfl
theorem knownB9order : ((boundedOriginalPalette 3 .B).get (ordinalB 9)).order=-3 := rfl
theorem knownB10leading : ((boundedOriginalPalette 3 .B).get (ordinalB 10)).leading=42 := rfl
theorem knownB10middle : ((boundedOriginalPalette 3 .B).get (ordinalB 10)).middle=1 := rfl
theorem knownB10order : ((boundedOriginalPalette 3 .B).get (ordinalB 10)).order=-3 := rfl
theorem knownB11leading : ((boundedOriginalPalette 3 .B).get (ordinalB 11)).leading=44 := rfl
theorem knownB11middle : ((boundedOriginalPalette 3 .B).get (ordinalB 11)).middle=-1 := rfl
theorem knownB11order : ((boundedOriginalPalette 3 .B).get (ordinalB 11)).order=-3 := rfl
theorem knownB12leading : ((boundedOriginalPalette 3 .B).get (ordinalB 12)).leading=21 := rfl
theorem knownB12middle : ((boundedOriginalPalette 3 .B).get (ordinalB 12)).middle=18 := rfl
theorem knownB12order : ((boundedOriginalPalette 3 .B).get (ordinalB 12)).order=-2 := rfl
theorem knownB13leading : ((boundedOriginalPalette 3 .B).get (ordinalB 13)).leading=23 := rfl
theorem knownB13middle : ((boundedOriginalPalette 3 .B).get (ordinalB 13)).middle=16 := rfl
theorem knownB13order : ((boundedOriginalPalette 3 .B).get (ordinalB 13)).order=-2 := rfl
theorem knownB14leading : ((boundedOriginalPalette 3 .B).get (ordinalB 14)).leading=25 := rfl
theorem knownB14middle : ((boundedOriginalPalette 3 .B).get (ordinalB 14)).middle=14 := rfl
theorem knownB14order : ((boundedOriginalPalette 3 .B).get (ordinalB 14)).order=-2 := rfl
theorem knownB15leading : ((boundedOriginalPalette 3 .B).get (ordinalB 15)).leading=27 := rfl
theorem knownB15middle : ((boundedOriginalPalette 3 .B).get (ordinalB 15)).middle=12 := rfl
theorem knownB15order : ((boundedOriginalPalette 3 .B).get (ordinalB 15)).order=-2 := rfl
theorem knownB16leading : ((boundedOriginalPalette 3 .B).get (ordinalB 16)).leading=29 := rfl
theorem knownB16middle : ((boundedOriginalPalette 3 .B).get (ordinalB 16)).middle=10 := rfl
theorem knownB16order : ((boundedOriginalPalette 3 .B).get (ordinalB 16)).order=-2 := rfl
theorem knownB17leading : ((boundedOriginalPalette 3 .B).get (ordinalB 17)).leading=31 := rfl
theorem knownB17middle : ((boundedOriginalPalette 3 .B).get (ordinalB 17)).middle=8 := rfl
theorem knownB17order : ((boundedOriginalPalette 3 .B).get (ordinalB 17)).order=-2 := rfl
theorem knownB18leading : ((boundedOriginalPalette 3 .B).get (ordinalB 18)).leading=33 := rfl
theorem knownB18middle : ((boundedOriginalPalette 3 .B).get (ordinalB 18)).middle=6 := rfl
theorem knownB18order : ((boundedOriginalPalette 3 .B).get (ordinalB 18)).order=-2 := rfl
theorem knownB19leading : ((boundedOriginalPalette 3 .B).get (ordinalB 19)).leading=35 := rfl
theorem knownB19middle : ((boundedOriginalPalette 3 .B).get (ordinalB 19)).middle=4 := rfl
theorem knownB19order : ((boundedOriginalPalette 3 .B).get (ordinalB 19)).order=-2 := rfl
theorem knownB20leading : ((boundedOriginalPalette 3 .B).get (ordinalB 20)).leading=37 := rfl
theorem knownB20middle : ((boundedOriginalPalette 3 .B).get (ordinalB 20)).middle=2 := rfl
theorem knownB20order : ((boundedOriginalPalette 3 .B).get (ordinalB 20)).order=-2 := rfl
theorem knownB21leading : ((boundedOriginalPalette 3 .B).get (ordinalB 21)).leading=39 := rfl
theorem knownB21middle : ((boundedOriginalPalette 3 .B).get (ordinalB 21)).middle=0 := rfl
theorem knownB21order : ((boundedOriginalPalette 3 .B).get (ordinalB 21)).order=-2 := rfl
theorem knownB22leading : ((boundedOriginalPalette 3 .B).get (ordinalB 22)).leading=18 := rfl
theorem knownB22middle : ((boundedOriginalPalette 3 .B).get (ordinalB 22)).middle=15 := rfl
theorem knownB22order : ((boundedOriginalPalette 3 .B).get (ordinalB 22)).order=-1 := rfl
theorem knownB23leading : ((boundedOriginalPalette 3 .B).get (ordinalB 23)).leading=20 := rfl
theorem knownB23middle : ((boundedOriginalPalette 3 .B).get (ordinalB 23)).middle=13 := rfl
theorem knownB23order : ((boundedOriginalPalette 3 .B).get (ordinalB 23)).order=-1 := rfl
theorem knownB24leading : ((boundedOriginalPalette 3 .B).get (ordinalB 24)).leading=22 := rfl
theorem knownB24middle : ((boundedOriginalPalette 3 .B).get (ordinalB 24)).middle=11 := rfl
theorem knownB24order : ((boundedOriginalPalette 3 .B).get (ordinalB 24)).order=-1 := rfl
theorem knownB25leading : ((boundedOriginalPalette 3 .B).get (ordinalB 25)).leading=24 := rfl
theorem knownB25middle : ((boundedOriginalPalette 3 .B).get (ordinalB 25)).middle=9 := rfl
theorem knownB25order : ((boundedOriginalPalette 3 .B).get (ordinalB 25)).order=-1 := rfl
theorem knownB26leading : ((boundedOriginalPalette 3 .B).get (ordinalB 26)).leading=26 := rfl
theorem knownB26middle : ((boundedOriginalPalette 3 .B).get (ordinalB 26)).middle=7 := rfl
theorem knownB26order : ((boundedOriginalPalette 3 .B).get (ordinalB 26)).order=-1 := rfl
theorem knownB27leading : ((boundedOriginalPalette 3 .B).get (ordinalB 27)).leading=28 := rfl
theorem knownB27middle : ((boundedOriginalPalette 3 .B).get (ordinalB 27)).middle=5 := rfl
theorem knownB27order : ((boundedOriginalPalette 3 .B).get (ordinalB 27)).order=-1 := rfl
theorem knownB28leading : ((boundedOriginalPalette 3 .B).get (ordinalB 28)).leading=30 := rfl
theorem knownB28middle : ((boundedOriginalPalette 3 .B).get (ordinalB 28)).middle=3 := rfl
theorem knownB28order : ((boundedOriginalPalette 3 .B).get (ordinalB 28)).order=-1 := rfl
theorem knownB29leading : ((boundedOriginalPalette 3 .B).get (ordinalB 29)).leading=32 := rfl
theorem knownB29middle : ((boundedOriginalPalette 3 .B).get (ordinalB 29)).middle=1 := rfl
theorem knownB29order : ((boundedOriginalPalette 3 .B).get (ordinalB 29)).order=-1 := rfl
theorem knownB30leading : ((boundedOriginalPalette 3 .B).get (ordinalB 30)).leading=34 := rfl
theorem knownB30middle : ((boundedOriginalPalette 3 .B).get (ordinalB 30)).middle=-1 := rfl
theorem knownB30order : ((boundedOriginalPalette 3 .B).get (ordinalB 30)).order=-1 := rfl
theorem knownB31leading : ((boundedOriginalPalette 3 .B).get (ordinalB 31)).leading=15 := rfl
theorem knownB31middle : ((boundedOriginalPalette 3 .B).get (ordinalB 31)).middle=14 := rfl
theorem knownB31order : ((boundedOriginalPalette 3 .B).get (ordinalB 31)).order=0 := rfl
theorem knownB32leading : ((boundedOriginalPalette 3 .B).get (ordinalB 32)).leading=17 := rfl
theorem knownB32middle : ((boundedOriginalPalette 3 .B).get (ordinalB 32)).middle=12 := rfl
theorem knownB32order : ((boundedOriginalPalette 3 .B).get (ordinalB 32)).order=0 := rfl
theorem knownB33leading : ((boundedOriginalPalette 3 .B).get (ordinalB 33)).leading=19 := rfl
theorem knownB33middle : ((boundedOriginalPalette 3 .B).get (ordinalB 33)).middle=10 := rfl
theorem knownB33order : ((boundedOriginalPalette 3 .B).get (ordinalB 33)).order=0 := rfl
theorem knownB34leading : ((boundedOriginalPalette 3 .B).get (ordinalB 34)).leading=21 := rfl
theorem knownB34middle : ((boundedOriginalPalette 3 .B).get (ordinalB 34)).middle=8 := rfl
theorem knownB34order : ((boundedOriginalPalette 3 .B).get (ordinalB 34)).order=0 := rfl
theorem knownB35leading : ((boundedOriginalPalette 3 .B).get (ordinalB 35)).leading=23 := rfl
theorem knownB35middle : ((boundedOriginalPalette 3 .B).get (ordinalB 35)).middle=6 := rfl
theorem knownB35order : ((boundedOriginalPalette 3 .B).get (ordinalB 35)).order=0 := rfl
theorem knownB36leading : ((boundedOriginalPalette 3 .B).get (ordinalB 36)).leading=25 := rfl
theorem knownB36middle : ((boundedOriginalPalette 3 .B).get (ordinalB 36)).middle=4 := rfl
theorem knownB36order : ((boundedOriginalPalette 3 .B).get (ordinalB 36)).order=0 := rfl
theorem knownB37leading : ((boundedOriginalPalette 3 .B).get (ordinalB 37)).leading=27 := rfl
theorem knownB37middle : ((boundedOriginalPalette 3 .B).get (ordinalB 37)).middle=2 := rfl
theorem knownB37order : ((boundedOriginalPalette 3 .B).get (ordinalB 37)).order=0 := rfl
theorem knownB38leading : ((boundedOriginalPalette 3 .B).get (ordinalB 38)).leading=29 := rfl
theorem knownB38middle : ((boundedOriginalPalette 3 .B).get (ordinalB 38)).middle=0 := rfl
theorem knownB38order : ((boundedOriginalPalette 3 .B).get (ordinalB 38)).order=0 := rfl
theorem knownB39leading : ((boundedOriginalPalette 3 .B).get (ordinalB 39)).leading=12 := rfl
theorem knownB39middle : ((boundedOriginalPalette 3 .B).get (ordinalB 39)).middle=11 := rfl
theorem knownB39order : ((boundedOriginalPalette 3 .B).get (ordinalB 39)).order=1 := rfl
theorem knownB40leading : ((boundedOriginalPalette 3 .B).get (ordinalB 40)).leading=14 := rfl
theorem knownB40middle : ((boundedOriginalPalette 3 .B).get (ordinalB 40)).middle=9 := rfl
theorem knownB40order : ((boundedOriginalPalette 3 .B).get (ordinalB 40)).order=1 := rfl
theorem knownB41leading : ((boundedOriginalPalette 3 .B).get (ordinalB 41)).leading=16 := rfl
theorem knownB41middle : ((boundedOriginalPalette 3 .B).get (ordinalB 41)).middle=7 := rfl
theorem knownB41order : ((boundedOriginalPalette 3 .B).get (ordinalB 41)).order=1 := rfl
theorem knownB42leading : ((boundedOriginalPalette 3 .B).get (ordinalB 42)).leading=18 := rfl
theorem knownB42middle : ((boundedOriginalPalette 3 .B).get (ordinalB 42)).middle=5 := rfl
theorem knownB42order : ((boundedOriginalPalette 3 .B).get (ordinalB 42)).order=1 := rfl
theorem knownB43leading : ((boundedOriginalPalette 3 .B).get (ordinalB 43)).leading=20 := rfl
theorem knownB43middle : ((boundedOriginalPalette 3 .B).get (ordinalB 43)).middle=3 := rfl
theorem knownB43order : ((boundedOriginalPalette 3 .B).get (ordinalB 43)).order=1 := rfl
theorem knownB44leading : ((boundedOriginalPalette 3 .B).get (ordinalB 44)).leading=22 := rfl
theorem knownB44middle : ((boundedOriginalPalette 3 .B).get (ordinalB 44)).middle=1 := rfl
theorem knownB44order : ((boundedOriginalPalette 3 .B).get (ordinalB 44)).order=1 := rfl
theorem knownB45leading : ((boundedOriginalPalette 3 .B).get (ordinalB 45)).leading=24 := rfl
theorem knownB45middle : ((boundedOriginalPalette 3 .B).get (ordinalB 45)).middle=-1 := rfl
theorem knownB45order : ((boundedOriginalPalette 3 .B).get (ordinalB 45)).order=1 := rfl
theorem knownB46leading : ((boundedOriginalPalette 3 .B).get (ordinalB 46)).leading=11 := rfl
theorem knownB46middle : ((boundedOriginalPalette 3 .B).get (ordinalB 46)).middle=8 := rfl
theorem knownB46order : ((boundedOriginalPalette 3 .B).get (ordinalB 46)).order=2 := rfl
theorem knownB47leading : ((boundedOriginalPalette 3 .B).get (ordinalB 47)).leading=13 := rfl
theorem knownB47middle : ((boundedOriginalPalette 3 .B).get (ordinalB 47)).middle=6 := rfl
theorem knownB47order : ((boundedOriginalPalette 3 .B).get (ordinalB 47)).order=2 := rfl
theorem knownB48leading : ((boundedOriginalPalette 3 .B).get (ordinalB 48)).leading=15 := rfl
theorem knownB48middle : ((boundedOriginalPalette 3 .B).get (ordinalB 48)).middle=4 := rfl
theorem knownB48order : ((boundedOriginalPalette 3 .B).get (ordinalB 48)).order=2 := rfl
theorem knownB49leading : ((boundedOriginalPalette 3 .B).get (ordinalB 49)).leading=17 := rfl
theorem knownB49middle : ((boundedOriginalPalette 3 .B).get (ordinalB 49)).middle=2 := rfl
theorem knownB49order : ((boundedOriginalPalette 3 .B).get (ordinalB 49)).order=2 := rfl
theorem knownB50leading : ((boundedOriginalPalette 3 .B).get (ordinalB 50)).leading=19 := rfl
theorem knownB50middle : ((boundedOriginalPalette 3 .B).get (ordinalB 50)).middle=0 := rfl
theorem knownB50order : ((boundedOriginalPalette 3 .B).get (ordinalB 50)).order=2 := rfl
theorem knownB51leading : ((boundedOriginalPalette 3 .B).get (ordinalB 51)).leading=8 := rfl
theorem knownB51middle : ((boundedOriginalPalette 3 .B).get (ordinalB 51)).middle=5 := rfl
theorem knownB51order : ((boundedOriginalPalette 3 .B).get (ordinalB 51)).order=3 := rfl
theorem knownB52leading : ((boundedOriginalPalette 3 .B).get (ordinalB 52)).leading=10 := rfl
theorem knownB52middle : ((boundedOriginalPalette 3 .B).get (ordinalB 52)).middle=3 := rfl
theorem knownB52order : ((boundedOriginalPalette 3 .B).get (ordinalB 52)).order=3 := rfl
theorem knownB53leading : ((boundedOriginalPalette 3 .B).get (ordinalB 53)).leading=12 := rfl
theorem knownB53middle : ((boundedOriginalPalette 3 .B).get (ordinalB 53)).middle=1 := rfl
theorem knownB53order : ((boundedOriginalPalette 3 .B).get (ordinalB 53)).order=3 := rfl
theorem knownB54leading : ((boundedOriginalPalette 3 .B).get (ordinalB 54)).leading=14 := rfl
theorem knownB54middle : ((boundedOriginalPalette 3 .B).get (ordinalB 54)).middle=-1 := rfl
theorem knownB54order : ((boundedOriginalPalette 3 .B).get (ordinalB 54)).order=3 := rfl
theorem knownB55leading : ((boundedOriginalPalette 3 .B).get (ordinalB 55)).leading=5 := rfl
theorem knownB55middle : ((boundedOriginalPalette 3 .B).get (ordinalB 55)).middle=4 := rfl
theorem knownB55order : ((boundedOriginalPalette 3 .B).get (ordinalB 55)).order=4 := rfl
theorem knownB56leading : ((boundedOriginalPalette 3 .B).get (ordinalB 56)).leading=7 := rfl
theorem knownB56middle : ((boundedOriginalPalette 3 .B).get (ordinalB 56)).middle=2 := rfl
theorem knownB56order : ((boundedOriginalPalette 3 .B).get (ordinalB 56)).order=4 := rfl
theorem knownB57leading : ((boundedOriginalPalette 3 .B).get (ordinalB 57)).leading=9 := rfl
theorem knownB57middle : ((boundedOriginalPalette 3 .B).get (ordinalB 57)).middle=0 := rfl
theorem knownB57order : ((boundedOriginalPalette 3 .B).get (ordinalB 57)).order=4 := rfl
theorem knownB58leading : ((boundedOriginalPalette 3 .B).get (ordinalB 58)).leading=2 := rfl
theorem knownB58middle : ((boundedOriginalPalette 3 .B).get (ordinalB 58)).middle=1 := rfl
theorem knownB58order : ((boundedOriginalPalette 3 .B).get (ordinalB 58)).order=5 := rfl
theorem knownB59leading : ((boundedOriginalPalette 3 .B).get (ordinalB 59)).leading=4 := rfl
theorem knownB59middle : ((boundedOriginalPalette 3 .B).get (ordinalB 59)).middle=-1 := rfl
theorem knownB59order : ((boundedOriginalPalette 3 .B).get (ordinalB 59)).order=5 := rfl
theorem knownB60leading : ((boundedOriginalPalette 3 .B).get (ordinalB 60)).leading=1 := rfl
theorem knownB60middle : ((boundedOriginalPalette 3 .B).get (ordinalB 60)).middle=0 := rfl
theorem knownB60order : ((boundedOriginalPalette 3 .B).get (ordinalB 60)).order=6 := rfl
theorem knownB61leading : ((boundedOriginalPalette 3 .B).get (ordinalB 61)).leading=0 := rfl
theorem knownB61middle : ((boundedOriginalPalette 3 .B).get (ordinalB 61)).middle=-1 := rfl
theorem knownB61order : ((boundedOriginalPalette 3 .B).get (ordinalB 61)).order=7 := rfl
theorem knownB62leading : ((boundedOriginalPalette 3 .B).get (ordinalB 62)).leading=1 := rfl
theorem knownB62middle : ((boundedOriginalPalette 3 .B).get (ordinalB 62)).middle=0 := rfl
theorem knownB62order : ((boundedOriginalPalette 3 .B).get (ordinalB 62)).order=8 := rfl
theorem knownB63leading : ((boundedOriginalPalette 3 .B).get (ordinalB 63)).leading=48 := rfl
theorem knownB63middle : ((boundedOriginalPalette 3 .B).get (ordinalB 63)).middle=-1 := rfl
theorem knownB63order : ((boundedOriginalPalette 3 .B).get (ordinalB 63)).order=8 := rfl
theorem knownB64leading : ((boundedOriginalPalette 3 .B).get (ordinalB 64)).leading=0 := rfl
theorem knownB64middle : ((boundedOriginalPalette 3 .B).get (ordinalB 64)).middle=-1 := rfl
theorem knownB64order : ((boundedOriginalPalette 3 .B).get (ordinalB 64)).order=9 := rfl
theorem knownB65leading : ((boundedOriginalPalette 3 .B).get (ordinalB 65)).leading=1 := rfl
theorem knownB65middle : ((boundedOriginalPalette 3 .B).get (ordinalB 65)).middle=0 := rfl
theorem knownB65order : ((boundedOriginalPalette 3 .B).get (ordinalB 65)).order=10 := rfl
theorem knownB66leading : ((boundedOriginalPalette 3 .B).get (ordinalB 66)).leading=44 := rfl
theorem knownB66middle : ((boundedOriginalPalette 3 .B).get (ordinalB 66)).middle=-1 := rfl
theorem knownB66order : ((boundedOriginalPalette 3 .B).get (ordinalB 66)).order=10 := rfl
theorem knownB67leading : ((boundedOriginalPalette 3 .B).get (ordinalB 67)).leading=0 := rfl
theorem knownB67middle : ((boundedOriginalPalette 3 .B).get (ordinalB 67)).middle=-1 := rfl
theorem knownB67order : ((boundedOriginalPalette 3 .B).get (ordinalB 67)).order=11 := rfl
theorem knownB68leading : ((boundedOriginalPalette 3 .B).get (ordinalB 68)).leading=1 := rfl
theorem knownB68middle : ((boundedOriginalPalette 3 .B).get (ordinalB 68)).middle=0 := rfl
theorem knownB68order : ((boundedOriginalPalette 3 .B).get (ordinalB 68)).order=12 := rfl
theorem knownB69leading : ((boundedOriginalPalette 3 .B).get (ordinalB 69)).leading=40 := rfl
theorem knownB69middle : ((boundedOriginalPalette 3 .B).get (ordinalB 69)).middle=-1 := rfl
theorem knownB69order : ((boundedOriginalPalette 3 .B).get (ordinalB 69)).order=12 := rfl
theorem finiteSum68 {M : Type*} [AddCommMonoid M] (f : Fin 68→M) :
    (∑ i,f i)=f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7+f 8+f 9+f 10+f 11+f 12+f 13+f 14+f 15+f 16+f 17+f 18+f 19+f 20+f 21+f 22+f 23+f 24+f 25+f 26+f 27+f 28+f 29+f 30+f 31+f 32+f 33+f 34+f 35+f 36+f 37+f 38+f 39+f 40+f 41+f 42+f 43+f 44+f 45+f 46+f 47+f 48+f 49+f 50+f 51+f 52+f 53+f 54+f 55+f 56+f 57+f 58+f 59+f 60+f 61+f 62+f 63+f 64+f 65+f 66+f 67 := by
  simp [Fin.sum_univ_succ,add_assoc]

theorem finiteSum70 {M : Type*} [AddCommMonoid M] (f : Fin 70→M) :
    (∑ i,f i)=f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7+f 8+f 9+f 10+f 11+f 12+f 13+f 14+f 15+f 16+f 17+f 18+f 19+f 20+f 21+f 22+f 23+f 24+f 25+f 26+f 27+f 28+f 29+f 30+f 31+f 32+f 33+f 34+f 35+f 36+f 37+f 38+f 39+f 40+f 41+f 42+f 43+f 44+f 45+f 46+f 47+f 48+f 49+f 50+f 51+f 52+f 53+f 54+f 55+f 56+f 57+f 58+f 59+f 60+f 61+f 62+f 63+f 64+f 65+f 66+f 67+f 68+f 69 := by
  simp [Fin.sum_univ_succ,add_assoc]

theorem finiteSum72 {M : Type*} [AddCommMonoid M] (f : Fin 72→M) :
    (∑ i,f i)=f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7+f 8+f 9+f 10+f 11+f 12+f 13+f 14+f 15+f 16+f 17+f 18+f 19+f 20+f 21+f 22+f 23+f 24+f 25+f 26+f 27+f 28+f 29+f 30+f 31+f 32+f 33+f 34+f 35+f 36+f 37+f 38+f 39+f 40+f 41+f 42+f 43+f 44+f 45+f 46+f 47+f 48+f 49+f 50+f 51+f 52+f 53+f 54+f 55+f 56+f 57+f 58+f 59+f 60+f 61+f 62+f 63+f 64+f 65+f 66+f 67+f 68+f 69+f 70+f 71 := by
  simp [Fin.sum_univ_succ,add_assoc]

theorem finiteSum81 {M : Type*} [AddCommMonoid M] (f : Fin 81→M) :
    (∑ i,f i)=f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7+f 8+f 9+f 10+f 11+f 12+f 13+f 14+f 15+f 16+f 17+f 18+f 19+f 20+f 21+f 22+f 23+f 24+f 25+f 26+f 27+f 28+f 29+f 30+f 31+f 32+f 33+f 34+f 35+f 36+f 37+f 38+f 39+f 40+f 41+f 42+f 43+f 44+f 45+f 46+f 47+f 48+f 49+f 50+f 51+f 52+f 53+f 54+f 55+f 56+f 57+f 58+f 59+f 60+f 61+f 62+f 63+f 64+f 65+f 66+f 67+f 68+f 69+f 70+f 71+f 72+f 73+f 74+f 75+f 76+f 77+f 78+f 79+f 80 := by
  simp [Fin.sum_univ_succ,add_assoc]

theorem asNumeral3_1 : ((0:Fin 2).succ:Fin 3)=1 := rfl
theorem asNumeral3_2 : ((0:Fin 1).succ.succ:Fin 3)=2 := rfl
theorem asNumeral7_1 : ((0:Fin 6).succ:Fin 7)=1 := rfl
theorem asNumeral7_2 : ((0:Fin 5).succ.succ:Fin 7)=2 := rfl
theorem asNumeral7_3 : ((0:Fin 4).succ.succ.succ:Fin 7)=3 := rfl
theorem asNumeral7_4 : ((0:Fin 3).succ.succ.succ.succ:Fin 7)=4 := rfl
theorem asNumeral7_5 : ((0:Fin 2).succ.succ.succ.succ.succ:Fin 7)=5 := rfl
theorem asNumeral7_6 : ((0:Fin 1).succ.succ.succ.succ.succ.succ:Fin 7)=6 := rfl
theorem asNumeral32_1 : ((0:Fin 31).succ:Fin 32)=1 := rfl
theorem asNumeral32_2 : ((0:Fin 30).succ.succ:Fin 32)=2 := rfl
theorem asNumeral32_3 : ((0:Fin 29).succ.succ.succ:Fin 32)=3 := rfl
theorem asNumeral32_4 : ((0:Fin 28).succ.succ.succ.succ:Fin 32)=4 := rfl
theorem asNumeral32_5 : ((0:Fin 27).succ.succ.succ.succ.succ:Fin 32)=5 := rfl
theorem asNumeral32_6 : ((0:Fin 26).succ.succ.succ.succ.succ.succ:Fin 32)=6 := rfl
theorem asNumeral32_7 : ((0:Fin 25).succ.succ.succ.succ.succ.succ.succ:Fin 32)=7 := rfl
theorem asNumeral32_8 : ((0:Fin 24).succ.succ.succ.succ.succ.succ.succ.succ:Fin 32)=8 := rfl
theorem asNumeral32_9 : ((0:Fin 23).succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 32)=9 := rfl
theorem asNumeral32_10 : ((0:Fin 22).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 32)=10 := rfl
theorem asNumeral32_11 : ((0:Fin 21).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 32)=11 := rfl
theorem asNumeral32_12 : ((0:Fin 20).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 32)=12 := rfl
theorem asNumeral32_13 : ((0:Fin 19).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 32)=13 := rfl
theorem asNumeral32_14 : ((0:Fin 18).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 32)=14 := rfl
theorem asNumeral32_15 : ((0:Fin 17).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 32)=15 := rfl
theorem asNumeral32_16 : ((0:Fin 16).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 32)=16 := rfl
theorem asNumeral32_17 : ((0:Fin 15).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 32)=17 := rfl
theorem asNumeral32_18 : ((0:Fin 14).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 32)=18 := rfl
theorem asNumeral32_19 : ((0:Fin 13).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 32)=19 := rfl
theorem asNumeral32_20 : ((0:Fin 12).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 32)=20 := rfl
theorem asNumeral32_21 : ((0:Fin 11).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 32)=21 := rfl
theorem asNumeral32_22 : ((0:Fin 10).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 32)=22 := rfl
theorem asNumeral32_23 : ((0:Fin 9).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 32)=23 := rfl
theorem asNumeral32_24 : ((0:Fin 8).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 32)=24 := rfl
theorem asNumeral32_25 : ((0:Fin 7).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 32)=25 := rfl
theorem asNumeral32_26 : ((0:Fin 6).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 32)=26 := rfl
theorem asNumeral32_27 : ((0:Fin 5).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 32)=27 := rfl
theorem asNumeral32_28 : ((0:Fin 4).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 32)=28 := rfl
theorem asNumeral32_29 : ((0:Fin 3).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 32)=29 := rfl
theorem asNumeral32_30 : ((0:Fin 2).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 32)=30 := rfl
theorem asNumeral32_31 : ((0:Fin 1).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 32)=31 := rfl
theorem asNumeral66_1 : ((0:Fin 65).succ:Fin 66)=1 := rfl
theorem asNumeral66_2 : ((0:Fin 64).succ.succ:Fin 66)=2 := rfl
theorem asNumeral66_3 : ((0:Fin 63).succ.succ.succ:Fin 66)=3 := rfl
theorem asNumeral66_4 : ((0:Fin 62).succ.succ.succ.succ:Fin 66)=4 := rfl
theorem asNumeral66_5 : ((0:Fin 61).succ.succ.succ.succ.succ:Fin 66)=5 := rfl
theorem asNumeral66_6 : ((0:Fin 60).succ.succ.succ.succ.succ.succ:Fin 66)=6 := rfl
theorem asNumeral66_7 : ((0:Fin 59).succ.succ.succ.succ.succ.succ.succ:Fin 66)=7 := rfl
theorem asNumeral66_8 : ((0:Fin 58).succ.succ.succ.succ.succ.succ.succ.succ:Fin 66)=8 := rfl
theorem asNumeral66_9 : ((0:Fin 57).succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 66)=9 := rfl
theorem asNumeral66_10 : ((0:Fin 56).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 66)=10 := rfl
theorem asNumeral66_11 : ((0:Fin 55).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 66)=11 := rfl
theorem asNumeral66_12 : ((0:Fin 54).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 66)=12 := rfl
theorem asNumeral66_13 : ((0:Fin 53).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 66)=13 := rfl
theorem asNumeral66_14 : ((0:Fin 52).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 66)=14 := rfl
theorem asNumeral66_15 : ((0:Fin 51).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 66)=15 := rfl
theorem asNumeral66_16 : ((0:Fin 50).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 66)=16 := rfl
theorem asNumeral66_17 : ((0:Fin 49).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 66)=17 := rfl
theorem asNumeral66_18 : ((0:Fin 48).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 66)=18 := rfl
theorem asNumeral66_19 : ((0:Fin 47).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 66)=19 := rfl
theorem asNumeral66_20 : ((0:Fin 46).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 66)=20 := rfl
theorem asNumeral66_21 : ((0:Fin 45).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 66)=21 := rfl
theorem asNumeral66_22 : ((0:Fin 44).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 66)=22 := rfl
theorem asNumeral66_23 : ((0:Fin 43).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 66)=23 := rfl
theorem asNumeral66_24 : ((0:Fin 42).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 66)=24 := rfl
theorem asNumeral66_25 : ((0:Fin 41).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 66)=25 := rfl
theorem asNumeral66_26 : ((0:Fin 40).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 66)=26 := rfl
theorem asNumeral66_27 : ((0:Fin 39).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 66)=27 := rfl
theorem asNumeral66_28 : ((0:Fin 38).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 66)=28 := rfl
theorem asNumeral66_29 : ((0:Fin 37).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 66)=29 := rfl
theorem asNumeral66_30 : ((0:Fin 36).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 66)=30 := rfl
theorem asNumeral66_31 : ((0:Fin 35).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 66)=31 := rfl
theorem asNumeral66_32 : ((0:Fin 34).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 66)=32 := rfl
theorem asNumeral66_33 : ((0:Fin 33).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 66)=33 := rfl
theorem asNumeral66_34 : ((0:Fin 32).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 66)=34 := rfl
theorem asNumeral66_35 : ((0:Fin 31).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 66)=35 := rfl
theorem asNumeral66_36 : ((0:Fin 30).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 66)=36 := rfl
theorem asNumeral66_37 : ((0:Fin 29).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 66)=37 := rfl
theorem asNumeral66_38 : ((0:Fin 28).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 66)=38 := rfl
theorem asNumeral66_39 : ((0:Fin 27).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 66)=39 := rfl
theorem asNumeral66_40 : ((0:Fin 26).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 66)=40 := rfl
theorem asNumeral66_41 : ((0:Fin 25).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 66)=41 := rfl
theorem asNumeral66_42 : ((0:Fin 24).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 66)=42 := rfl
theorem asNumeral66_43 : ((0:Fin 23).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 66)=43 := rfl
theorem asNumeral66_44 : ((0:Fin 22).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 66)=44 := rfl
theorem asNumeral66_45 : ((0:Fin 21).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 66)=45 := rfl
theorem asNumeral66_46 : ((0:Fin 20).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 66)=46 := rfl
theorem asNumeral66_47 : ((0:Fin 19).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 66)=47 := rfl
theorem asNumeral66_48 : ((0:Fin 18).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 66)=48 := rfl
theorem asNumeral66_49 : ((0:Fin 17).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 66)=49 := rfl
theorem asNumeral66_50 : ((0:Fin 16).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 66)=50 := rfl
theorem asNumeral66_51 : ((0:Fin 15).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 66)=51 := rfl
theorem asNumeral66_52 : ((0:Fin 14).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 66)=52 := rfl
theorem asNumeral66_53 : ((0:Fin 13).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 66)=53 := rfl
theorem asNumeral66_54 : ((0:Fin 12).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 66)=54 := rfl
theorem asNumeral66_55 : ((0:Fin 11).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 66)=55 := rfl
theorem asNumeral66_56 : ((0:Fin 10).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 66)=56 := rfl
theorem asNumeral66_57 : ((0:Fin 9).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 66)=57 := rfl
theorem asNumeral66_58 : ((0:Fin 8).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 66)=58 := rfl
theorem asNumeral66_59 : ((0:Fin 7).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 66)=59 := rfl
theorem asNumeral66_60 : ((0:Fin 6).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 66)=60 := rfl
theorem asNumeral66_61 : ((0:Fin 5).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 66)=61 := rfl
theorem asNumeral66_62 : ((0:Fin 4).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 66)=62 := rfl
theorem asNumeral66_63 : ((0:Fin 3).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 66)=63 := rfl
theorem asNumeral66_64 : ((0:Fin 2).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 66)=64 := rfl
theorem asNumeral66_65 : ((0:Fin 1).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 66)=65 := rfl
theorem asNumeral68_1 : ((0:Fin 67).succ:Fin 68)=1 := rfl
theorem asNumeral68_2 : ((0:Fin 66).succ.succ:Fin 68)=2 := rfl
theorem asNumeral68_3 : ((0:Fin 65).succ.succ.succ:Fin 68)=3 := rfl
theorem asNumeral68_4 : ((0:Fin 64).succ.succ.succ.succ:Fin 68)=4 := rfl
theorem asNumeral68_5 : ((0:Fin 63).succ.succ.succ.succ.succ:Fin 68)=5 := rfl
theorem asNumeral68_6 : ((0:Fin 62).succ.succ.succ.succ.succ.succ:Fin 68)=6 := rfl
theorem asNumeral68_7 : ((0:Fin 61).succ.succ.succ.succ.succ.succ.succ:Fin 68)=7 := rfl
theorem asNumeral68_8 : ((0:Fin 60).succ.succ.succ.succ.succ.succ.succ.succ:Fin 68)=8 := rfl
theorem asNumeral68_9 : ((0:Fin 59).succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 68)=9 := rfl
theorem asNumeral68_10 : ((0:Fin 58).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 68)=10 := rfl
theorem asNumeral68_11 : ((0:Fin 57).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 68)=11 := rfl
theorem asNumeral68_12 : ((0:Fin 56).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 68)=12 := rfl
theorem asNumeral68_13 : ((0:Fin 55).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 68)=13 := rfl
theorem asNumeral68_14 : ((0:Fin 54).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 68)=14 := rfl
theorem asNumeral68_15 : ((0:Fin 53).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 68)=15 := rfl
theorem asNumeral68_16 : ((0:Fin 52).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 68)=16 := rfl
theorem asNumeral68_17 : ((0:Fin 51).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 68)=17 := rfl
theorem asNumeral68_18 : ((0:Fin 50).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 68)=18 := rfl
theorem asNumeral68_19 : ((0:Fin 49).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 68)=19 := rfl
theorem asNumeral68_20 : ((0:Fin 48).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 68)=20 := rfl
theorem asNumeral68_21 : ((0:Fin 47).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 68)=21 := rfl
theorem asNumeral68_22 : ((0:Fin 46).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 68)=22 := rfl
theorem asNumeral68_23 : ((0:Fin 45).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 68)=23 := rfl
theorem asNumeral68_24 : ((0:Fin 44).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 68)=24 := rfl
theorem asNumeral68_25 : ((0:Fin 43).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 68)=25 := rfl
theorem asNumeral68_26 : ((0:Fin 42).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 68)=26 := rfl
theorem asNumeral68_27 : ((0:Fin 41).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 68)=27 := rfl
theorem asNumeral68_28 : ((0:Fin 40).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 68)=28 := rfl
theorem asNumeral68_29 : ((0:Fin 39).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 68)=29 := rfl
theorem asNumeral68_30 : ((0:Fin 38).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 68)=30 := rfl
theorem asNumeral68_31 : ((0:Fin 37).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 68)=31 := rfl
theorem asNumeral68_32 : ((0:Fin 36).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 68)=32 := rfl
theorem asNumeral68_33 : ((0:Fin 35).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 68)=33 := rfl
theorem asNumeral68_34 : ((0:Fin 34).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 68)=34 := rfl
theorem asNumeral68_35 : ((0:Fin 33).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 68)=35 := rfl
theorem asNumeral68_36 : ((0:Fin 32).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 68)=36 := rfl
theorem asNumeral68_37 : ((0:Fin 31).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 68)=37 := rfl
theorem asNumeral68_38 : ((0:Fin 30).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 68)=38 := rfl
theorem asNumeral68_39 : ((0:Fin 29).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 68)=39 := rfl
theorem asNumeral68_40 : ((0:Fin 28).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 68)=40 := rfl
theorem asNumeral68_41 : ((0:Fin 27).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 68)=41 := rfl
theorem asNumeral68_42 : ((0:Fin 26).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 68)=42 := rfl
theorem asNumeral68_43 : ((0:Fin 25).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 68)=43 := rfl
theorem asNumeral68_44 : ((0:Fin 24).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 68)=44 := rfl
theorem asNumeral68_45 : ((0:Fin 23).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 68)=45 := rfl
theorem asNumeral68_46 : ((0:Fin 22).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 68)=46 := rfl
theorem asNumeral68_47 : ((0:Fin 21).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 68)=47 := rfl
theorem asNumeral68_48 : ((0:Fin 20).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 68)=48 := rfl
theorem asNumeral68_49 : ((0:Fin 19).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 68)=49 := rfl
theorem asNumeral68_50 : ((0:Fin 18).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 68)=50 := rfl
theorem asNumeral68_51 : ((0:Fin 17).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 68)=51 := rfl
theorem asNumeral68_52 : ((0:Fin 16).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 68)=52 := rfl
theorem asNumeral68_53 : ((0:Fin 15).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 68)=53 := rfl
theorem asNumeral68_54 : ((0:Fin 14).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 68)=54 := rfl
theorem asNumeral68_55 : ((0:Fin 13).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 68)=55 := rfl
theorem asNumeral68_56 : ((0:Fin 12).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 68)=56 := rfl
theorem asNumeral68_57 : ((0:Fin 11).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 68)=57 := rfl
theorem asNumeral68_58 : ((0:Fin 10).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 68)=58 := rfl
theorem asNumeral68_59 : ((0:Fin 9).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 68)=59 := rfl
theorem asNumeral68_60 : ((0:Fin 8).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 68)=60 := rfl
theorem asNumeral68_61 : ((0:Fin 7).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 68)=61 := rfl
theorem asNumeral68_62 : ((0:Fin 6).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 68)=62 := rfl
theorem asNumeral68_63 : ((0:Fin 5).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 68)=63 := rfl
theorem asNumeral68_64 : ((0:Fin 4).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 68)=64 := rfl
theorem asNumeral68_65 : ((0:Fin 3).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 68)=65 := rfl
theorem asNumeral68_66 : ((0:Fin 2).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 68)=66 := rfl
theorem asNumeral68_67 : ((0:Fin 1).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 68)=67 := rfl
theorem asNumeral70_1 : ((0:Fin 69).succ:Fin 70)=1 := rfl
theorem asNumeral70_2 : ((0:Fin 68).succ.succ:Fin 70)=2 := rfl
theorem asNumeral70_3 : ((0:Fin 67).succ.succ.succ:Fin 70)=3 := rfl
theorem asNumeral70_4 : ((0:Fin 66).succ.succ.succ.succ:Fin 70)=4 := rfl
theorem asNumeral70_5 : ((0:Fin 65).succ.succ.succ.succ.succ:Fin 70)=5 := rfl
theorem asNumeral70_6 : ((0:Fin 64).succ.succ.succ.succ.succ.succ:Fin 70)=6 := rfl
theorem asNumeral70_7 : ((0:Fin 63).succ.succ.succ.succ.succ.succ.succ:Fin 70)=7 := rfl
theorem asNumeral70_8 : ((0:Fin 62).succ.succ.succ.succ.succ.succ.succ.succ:Fin 70)=8 := rfl
theorem asNumeral70_9 : ((0:Fin 61).succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 70)=9 := rfl
theorem asNumeral70_10 : ((0:Fin 60).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 70)=10 := rfl
theorem asNumeral70_11 : ((0:Fin 59).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 70)=11 := rfl
theorem asNumeral70_12 : ((0:Fin 58).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 70)=12 := rfl
theorem asNumeral70_13 : ((0:Fin 57).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 70)=13 := rfl
theorem asNumeral70_14 : ((0:Fin 56).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 70)=14 := rfl
theorem asNumeral70_15 : ((0:Fin 55).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 70)=15 := rfl
theorem asNumeral70_16 : ((0:Fin 54).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 70)=16 := rfl
theorem asNumeral70_17 : ((0:Fin 53).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 70)=17 := rfl
theorem asNumeral70_18 : ((0:Fin 52).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 70)=18 := rfl
theorem asNumeral70_19 : ((0:Fin 51).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 70)=19 := rfl
theorem asNumeral70_20 : ((0:Fin 50).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 70)=20 := rfl
theorem asNumeral70_21 : ((0:Fin 49).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 70)=21 := rfl
theorem asNumeral70_22 : ((0:Fin 48).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 70)=22 := rfl
theorem asNumeral70_23 : ((0:Fin 47).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 70)=23 := rfl
theorem asNumeral70_24 : ((0:Fin 46).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 70)=24 := rfl
theorem asNumeral70_25 : ((0:Fin 45).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 70)=25 := rfl
theorem asNumeral70_26 : ((0:Fin 44).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 70)=26 := rfl
theorem asNumeral70_27 : ((0:Fin 43).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 70)=27 := rfl
theorem asNumeral70_28 : ((0:Fin 42).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 70)=28 := rfl
theorem asNumeral70_29 : ((0:Fin 41).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 70)=29 := rfl
theorem asNumeral70_30 : ((0:Fin 40).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 70)=30 := rfl
theorem asNumeral70_31 : ((0:Fin 39).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 70)=31 := rfl
theorem asNumeral70_32 : ((0:Fin 38).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 70)=32 := rfl
theorem asNumeral70_33 : ((0:Fin 37).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 70)=33 := rfl
theorem asNumeral70_34 : ((0:Fin 36).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 70)=34 := rfl
theorem asNumeral70_35 : ((0:Fin 35).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 70)=35 := rfl
theorem asNumeral70_36 : ((0:Fin 34).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 70)=36 := rfl
theorem asNumeral70_37 : ((0:Fin 33).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 70)=37 := rfl
theorem asNumeral70_38 : ((0:Fin 32).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 70)=38 := rfl
theorem asNumeral70_39 : ((0:Fin 31).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 70)=39 := rfl
theorem asNumeral70_40 : ((0:Fin 30).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 70)=40 := rfl
theorem asNumeral70_41 : ((0:Fin 29).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 70)=41 := rfl
theorem asNumeral70_42 : ((0:Fin 28).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 70)=42 := rfl
theorem asNumeral70_43 : ((0:Fin 27).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 70)=43 := rfl
theorem asNumeral70_44 : ((0:Fin 26).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 70)=44 := rfl
theorem asNumeral70_45 : ((0:Fin 25).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 70)=45 := rfl
theorem asNumeral70_46 : ((0:Fin 24).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 70)=46 := rfl
theorem asNumeral70_47 : ((0:Fin 23).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 70)=47 := rfl
theorem asNumeral70_48 : ((0:Fin 22).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 70)=48 := rfl
theorem asNumeral70_49 : ((0:Fin 21).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 70)=49 := rfl
theorem asNumeral70_50 : ((0:Fin 20).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 70)=50 := rfl
theorem asNumeral70_51 : ((0:Fin 19).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 70)=51 := rfl
theorem asNumeral70_52 : ((0:Fin 18).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 70)=52 := rfl
theorem asNumeral70_53 : ((0:Fin 17).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 70)=53 := rfl
theorem asNumeral70_54 : ((0:Fin 16).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 70)=54 := rfl
theorem asNumeral70_55 : ((0:Fin 15).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 70)=55 := rfl
theorem asNumeral70_56 : ((0:Fin 14).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 70)=56 := rfl
theorem asNumeral70_57 : ((0:Fin 13).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 70)=57 := rfl
theorem asNumeral70_58 : ((0:Fin 12).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 70)=58 := rfl
theorem asNumeral70_59 : ((0:Fin 11).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 70)=59 := rfl
theorem asNumeral70_60 : ((0:Fin 10).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 70)=60 := rfl
theorem asNumeral70_61 : ((0:Fin 9).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 70)=61 := rfl
theorem asNumeral70_62 : ((0:Fin 8).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 70)=62 := rfl
theorem asNumeral70_63 : ((0:Fin 7).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 70)=63 := rfl
theorem asNumeral70_64 : ((0:Fin 6).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 70)=64 := rfl
theorem asNumeral70_65 : ((0:Fin 5).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 70)=65 := rfl
theorem asNumeral70_66 : ((0:Fin 4).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 70)=66 := rfl
theorem asNumeral70_67 : ((0:Fin 3).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 70)=67 := rfl
theorem asNumeral70_68 : ((0:Fin 2).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 70)=68 := rfl
theorem asNumeral70_69 : ((0:Fin 1).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 70)=69 := rfl
theorem asNumeral72_1 : ((0:Fin 71).succ:Fin 72)=1 := rfl
theorem asNumeral72_2 : ((0:Fin 70).succ.succ:Fin 72)=2 := rfl
theorem asNumeral72_3 : ((0:Fin 69).succ.succ.succ:Fin 72)=3 := rfl
theorem asNumeral72_4 : ((0:Fin 68).succ.succ.succ.succ:Fin 72)=4 := rfl
theorem asNumeral72_5 : ((0:Fin 67).succ.succ.succ.succ.succ:Fin 72)=5 := rfl
theorem asNumeral72_6 : ((0:Fin 66).succ.succ.succ.succ.succ.succ:Fin 72)=6 := rfl
theorem asNumeral72_7 : ((0:Fin 65).succ.succ.succ.succ.succ.succ.succ:Fin 72)=7 := rfl
theorem asNumeral72_8 : ((0:Fin 64).succ.succ.succ.succ.succ.succ.succ.succ:Fin 72)=8 := rfl
theorem asNumeral72_9 : ((0:Fin 63).succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 72)=9 := rfl
theorem asNumeral72_10 : ((0:Fin 62).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 72)=10 := rfl
theorem asNumeral72_11 : ((0:Fin 61).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 72)=11 := rfl
theorem asNumeral72_12 : ((0:Fin 60).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 72)=12 := rfl
theorem asNumeral72_13 : ((0:Fin 59).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 72)=13 := rfl
theorem asNumeral72_14 : ((0:Fin 58).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 72)=14 := rfl
theorem asNumeral72_15 : ((0:Fin 57).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 72)=15 := rfl
theorem asNumeral72_16 : ((0:Fin 56).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 72)=16 := rfl
theorem asNumeral72_17 : ((0:Fin 55).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 72)=17 := rfl
theorem asNumeral72_18 : ((0:Fin 54).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 72)=18 := rfl
theorem asNumeral72_19 : ((0:Fin 53).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 72)=19 := rfl
theorem asNumeral72_20 : ((0:Fin 52).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 72)=20 := rfl
theorem asNumeral72_21 : ((0:Fin 51).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 72)=21 := rfl
theorem asNumeral72_22 : ((0:Fin 50).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 72)=22 := rfl
theorem asNumeral72_23 : ((0:Fin 49).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 72)=23 := rfl
theorem asNumeral72_24 : ((0:Fin 48).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 72)=24 := rfl
theorem asNumeral72_25 : ((0:Fin 47).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 72)=25 := rfl
theorem asNumeral72_26 : ((0:Fin 46).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 72)=26 := rfl
theorem asNumeral72_27 : ((0:Fin 45).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 72)=27 := rfl
theorem asNumeral72_28 : ((0:Fin 44).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 72)=28 := rfl
theorem asNumeral72_29 : ((0:Fin 43).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 72)=29 := rfl
theorem asNumeral72_30 : ((0:Fin 42).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 72)=30 := rfl
theorem asNumeral72_31 : ((0:Fin 41).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 72)=31 := rfl
theorem asNumeral72_32 : ((0:Fin 40).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 72)=32 := rfl
theorem asNumeral72_33 : ((0:Fin 39).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 72)=33 := rfl
theorem asNumeral72_34 : ((0:Fin 38).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 72)=34 := rfl
theorem asNumeral72_35 : ((0:Fin 37).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 72)=35 := rfl
theorem asNumeral72_36 : ((0:Fin 36).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 72)=36 := rfl
theorem asNumeral72_37 : ((0:Fin 35).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 72)=37 := rfl
theorem asNumeral72_38 : ((0:Fin 34).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 72)=38 := rfl
theorem asNumeral72_39 : ((0:Fin 33).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 72)=39 := rfl
theorem asNumeral72_40 : ((0:Fin 32).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 72)=40 := rfl
theorem asNumeral72_41 : ((0:Fin 31).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 72)=41 := rfl
theorem asNumeral72_42 : ((0:Fin 30).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 72)=42 := rfl
theorem asNumeral72_43 : ((0:Fin 29).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 72)=43 := rfl
theorem asNumeral72_44 : ((0:Fin 28).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 72)=44 := rfl
theorem asNumeral72_45 : ((0:Fin 27).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 72)=45 := rfl
theorem asNumeral72_46 : ((0:Fin 26).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 72)=46 := rfl
theorem asNumeral72_47 : ((0:Fin 25).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 72)=47 := rfl
theorem asNumeral72_48 : ((0:Fin 24).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 72)=48 := rfl
theorem asNumeral72_49 : ((0:Fin 23).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 72)=49 := rfl
theorem asNumeral72_50 : ((0:Fin 22).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 72)=50 := rfl
theorem asNumeral72_51 : ((0:Fin 21).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 72)=51 := rfl
theorem asNumeral72_52 : ((0:Fin 20).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 72)=52 := rfl
theorem asNumeral72_53 : ((0:Fin 19).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 72)=53 := rfl
theorem asNumeral72_54 : ((0:Fin 18).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 72)=54 := rfl
theorem asNumeral72_55 : ((0:Fin 17).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 72)=55 := rfl
theorem asNumeral72_56 : ((0:Fin 16).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 72)=56 := rfl
theorem asNumeral72_57 : ((0:Fin 15).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 72)=57 := rfl
theorem asNumeral72_58 : ((0:Fin 14).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 72)=58 := rfl
theorem asNumeral72_59 : ((0:Fin 13).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 72)=59 := rfl
theorem asNumeral72_60 : ((0:Fin 12).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 72)=60 := rfl
theorem asNumeral72_61 : ((0:Fin 11).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 72)=61 := rfl
theorem asNumeral72_62 : ((0:Fin 10).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 72)=62 := rfl
theorem asNumeral72_63 : ((0:Fin 9).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 72)=63 := rfl
theorem asNumeral72_64 : ((0:Fin 8).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 72)=64 := rfl
theorem asNumeral72_65 : ((0:Fin 7).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 72)=65 := rfl
theorem asNumeral72_66 : ((0:Fin 6).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 72)=66 := rfl
theorem asNumeral72_67 : ((0:Fin 5).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 72)=67 := rfl
theorem asNumeral72_68 : ((0:Fin 4).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 72)=68 := rfl
theorem asNumeral72_69 : ((0:Fin 3).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 72)=69 := rfl
theorem asNumeral72_70 : ((0:Fin 2).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 72)=70 := rfl
theorem asNumeral72_71 : ((0:Fin 1).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 72)=71 := rfl
theorem asNumeral81_1 : ((0:Fin 80).succ:Fin 81)=1 := rfl
theorem asNumeral81_2 : ((0:Fin 79).succ.succ:Fin 81)=2 := rfl
theorem asNumeral81_3 : ((0:Fin 78).succ.succ.succ:Fin 81)=3 := rfl
theorem asNumeral81_4 : ((0:Fin 77).succ.succ.succ.succ:Fin 81)=4 := rfl
theorem asNumeral81_5 : ((0:Fin 76).succ.succ.succ.succ.succ:Fin 81)=5 := rfl
theorem asNumeral81_6 : ((0:Fin 75).succ.succ.succ.succ.succ.succ:Fin 81)=6 := rfl
theorem asNumeral81_7 : ((0:Fin 74).succ.succ.succ.succ.succ.succ.succ:Fin 81)=7 := rfl
theorem asNumeral81_8 : ((0:Fin 73).succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=8 := rfl
theorem asNumeral81_9 : ((0:Fin 72).succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=9 := rfl
theorem asNumeral81_10 : ((0:Fin 71).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=10 := rfl
theorem asNumeral81_11 : ((0:Fin 70).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=11 := rfl
theorem asNumeral81_12 : ((0:Fin 69).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=12 := rfl
theorem asNumeral81_13 : ((0:Fin 68).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=13 := rfl
theorem asNumeral81_14 : ((0:Fin 67).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=14 := rfl
theorem asNumeral81_15 : ((0:Fin 66).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=15 := rfl
theorem asNumeral81_16 : ((0:Fin 65).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=16 := rfl
theorem asNumeral81_17 : ((0:Fin 64).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=17 := rfl
theorem asNumeral81_18 : ((0:Fin 63).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=18 := rfl
theorem asNumeral81_19 : ((0:Fin 62).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=19 := rfl
theorem asNumeral81_20 : ((0:Fin 61).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=20 := rfl
theorem asNumeral81_21 : ((0:Fin 60).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=21 := rfl
theorem asNumeral81_22 : ((0:Fin 59).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=22 := rfl
theorem asNumeral81_23 : ((0:Fin 58).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=23 := rfl
theorem asNumeral81_24 : ((0:Fin 57).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=24 := rfl
theorem asNumeral81_25 : ((0:Fin 56).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=25 := rfl
theorem asNumeral81_26 : ((0:Fin 55).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=26 := rfl
theorem asNumeral81_27 : ((0:Fin 54).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=27 := rfl
theorem asNumeral81_28 : ((0:Fin 53).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=28 := rfl
theorem asNumeral81_29 : ((0:Fin 52).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=29 := rfl
theorem asNumeral81_30 : ((0:Fin 51).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=30 := rfl
theorem asNumeral81_31 : ((0:Fin 50).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=31 := rfl
theorem asNumeral81_32 : ((0:Fin 49).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=32 := rfl
theorem asNumeral81_33 : ((0:Fin 48).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=33 := rfl
theorem asNumeral81_34 : ((0:Fin 47).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=34 := rfl
theorem asNumeral81_35 : ((0:Fin 46).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=35 := rfl
theorem asNumeral81_36 : ((0:Fin 45).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=36 := rfl
theorem asNumeral81_37 : ((0:Fin 44).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=37 := rfl
theorem asNumeral81_38 : ((0:Fin 43).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=38 := rfl
theorem asNumeral81_39 : ((0:Fin 42).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=39 := rfl
theorem asNumeral81_40 : ((0:Fin 41).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=40 := rfl
theorem asNumeral81_41 : ((0:Fin 40).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=41 := rfl
theorem asNumeral81_42 : ((0:Fin 39).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=42 := rfl
theorem asNumeral81_43 : ((0:Fin 38).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=43 := rfl
theorem asNumeral81_44 : ((0:Fin 37).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=44 := rfl
theorem asNumeral81_45 : ((0:Fin 36).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=45 := rfl
theorem asNumeral81_46 : ((0:Fin 35).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=46 := rfl
theorem asNumeral81_47 : ((0:Fin 34).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=47 := rfl
theorem asNumeral81_48 : ((0:Fin 33).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=48 := rfl
theorem asNumeral81_49 : ((0:Fin 32).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=49 := rfl
theorem asNumeral81_50 : ((0:Fin 31).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=50 := rfl
theorem asNumeral81_51 : ((0:Fin 30).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=51 := rfl
theorem asNumeral81_52 : ((0:Fin 29).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=52 := rfl
theorem asNumeral81_53 : ((0:Fin 28).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=53 := rfl
theorem asNumeral81_54 : ((0:Fin 27).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=54 := rfl
theorem asNumeral81_55 : ((0:Fin 26).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=55 := rfl
theorem asNumeral81_56 : ((0:Fin 25).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=56 := rfl
theorem asNumeral81_57 : ((0:Fin 24).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=57 := rfl
theorem asNumeral81_58 : ((0:Fin 23).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=58 := rfl
theorem asNumeral81_59 : ((0:Fin 22).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=59 := rfl
theorem asNumeral81_60 : ((0:Fin 21).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=60 := rfl
theorem asNumeral81_61 : ((0:Fin 20).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=61 := rfl
theorem asNumeral81_62 : ((0:Fin 19).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=62 := rfl
theorem asNumeral81_63 : ((0:Fin 18).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=63 := rfl
theorem asNumeral81_64 : ((0:Fin 17).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=64 := rfl
theorem asNumeral81_65 : ((0:Fin 16).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=65 := rfl
theorem asNumeral81_66 : ((0:Fin 15).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=66 := rfl
theorem asNumeral81_67 : ((0:Fin 14).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=67 := rfl
theorem asNumeral81_68 : ((0:Fin 13).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=68 := rfl
theorem asNumeral81_69 : ((0:Fin 12).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=69 := rfl
theorem asNumeral81_70 : ((0:Fin 11).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=70 := rfl
theorem asNumeral81_71 : ((0:Fin 10).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=71 := rfl
theorem asNumeral81_72 : ((0:Fin 9).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=72 := rfl
theorem asNumeral81_73 : ((0:Fin 8).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=73 := rfl
theorem asNumeral81_74 : ((0:Fin 7).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=74 := rfl
theorem asNumeral81_75 : ((0:Fin 6).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=75 := rfl
theorem asNumeral81_76 : ((0:Fin 5).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=76 := rfl
theorem asNumeral81_77 : ((0:Fin 4).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=77 := rfl
theorem asNumeral81_78 : ((0:Fin 3).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=78 := rfl
theorem asNumeral81_79 : ((0:Fin 2).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=79 := rfl
theorem asNumeral81_80 : ((0:Fin 1).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 81)=80 := rfl
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint3
