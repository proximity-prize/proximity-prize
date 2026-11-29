import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveModel2PackedLaws
import ProximityPrize.SubmissionBinaryLower.BetaKernelJ0Sums
import ProximityPrize.SubmissionBinaryLower.BetaKernelJ0PaletteValues
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint2
open BetaKernelPositiveModel2Rows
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

theorem sumOriginalKinds (P : PackedInput 2) (f : LevelOneRootColumn → ℤ) :
    (∑ k : Fin 3, ∑ i, f ((boundedOriginalPalette 2 (nodeKindOfIndex k)).get i) *
       P.nodeColumn (nodeKindOfIndex k) i) =
      (∑ i, f ((boundedOriginalPalette 2 .H).get i) * P.nodeColumn .H i) + (∑ i, f ((boundedOriginalPalette 2 .T).get i) * P.nodeColumn .T i) + (∑ i, f ((boundedOriginalPalette 2 .B).get i) * P.nodeColumn .B i) := by
  rw [Fin.sum_univ_three]
  rfl

def ordinalExt (i : Fin 41) : Fin (boundedExteriorPalette 2).length := ⟨i.val,by
  rw [show (boundedExteriorPalette 2).length=41 by decide +kernel]; exact i.isLt⟩
theorem sumOrdinalExt {M : Type*} [AddCommMonoid M] (f : Fin (boundedExteriorPalette 2).length → M) :
    (∑ i,f i)=(∑ i : Fin 41,f (ordinalExt i)) := by
  apply Fintype.sum_equiv (finCongr (show (boundedExteriorPalette 2).length=41 by decide +kernel))
  intro i; apply congrArg f; apply Fin.ext; rfl

theorem knownExt0leading : ((boundedExteriorPalette 2).get (ordinalExt 0)).leading=17 := rfl
theorem knownExt0middle : ((boundedExteriorPalette 2).get (ordinalExt 0)).middle=15 := rfl
theorem knownExt0order : ((boundedExteriorPalette 2).get (ordinalExt 0)).order=-3 := rfl
theorem knownExt1leading : ((boundedExteriorPalette 2).get (ordinalExt 1)).leading=19 := rfl
theorem knownExt1middle : ((boundedExteriorPalette 2).get (ordinalExt 1)).middle=13 := rfl
theorem knownExt1order : ((boundedExteriorPalette 2).get (ordinalExt 1)).order=-3 := rfl
theorem knownExt2leading : ((boundedExteriorPalette 2).get (ordinalExt 2)).leading=21 := rfl
theorem knownExt2middle : ((boundedExteriorPalette 2).get (ordinalExt 2)).middle=11 := rfl
theorem knownExt2order : ((boundedExteriorPalette 2).get (ordinalExt 2)).order=-3 := rfl
theorem knownExt3leading : ((boundedExteriorPalette 2).get (ordinalExt 3)).leading=23 := rfl
theorem knownExt3middle : ((boundedExteriorPalette 2).get (ordinalExt 3)).middle=9 := rfl
theorem knownExt3order : ((boundedExteriorPalette 2).get (ordinalExt 3)).order=-3 := rfl
theorem knownExt4leading : ((boundedExteriorPalette 2).get (ordinalExt 4)).leading=25 := rfl
theorem knownExt4middle : ((boundedExteriorPalette 2).get (ordinalExt 4)).middle=7 := rfl
theorem knownExt4order : ((boundedExteriorPalette 2).get (ordinalExt 4)).order=-3 := rfl
theorem knownExt5leading : ((boundedExteriorPalette 2).get (ordinalExt 5)).leading=27 := rfl
theorem knownExt5middle : ((boundedExteriorPalette 2).get (ordinalExt 5)).middle=5 := rfl
theorem knownExt5order : ((boundedExteriorPalette 2).get (ordinalExt 5)).order=-3 := rfl
theorem knownExt6leading : ((boundedExteriorPalette 2).get (ordinalExt 6)).leading=29 := rfl
theorem knownExt6middle : ((boundedExteriorPalette 2).get (ordinalExt 6)).middle=3 := rfl
theorem knownExt6order : ((boundedExteriorPalette 2).get (ordinalExt 6)).order=-3 := rfl
theorem knownExt7leading : ((boundedExteriorPalette 2).get (ordinalExt 7)).leading=31 := rfl
theorem knownExt7middle : ((boundedExteriorPalette 2).get (ordinalExt 7)).middle=1 := rfl
theorem knownExt7order : ((boundedExteriorPalette 2).get (ordinalExt 7)).order=-3 := rfl
theorem knownExt8leading : ((boundedExteriorPalette 2).get (ordinalExt 8)).leading=14 := rfl
theorem knownExt8middle : ((boundedExteriorPalette 2).get (ordinalExt 8)).middle=12 := rfl
theorem knownExt8order : ((boundedExteriorPalette 2).get (ordinalExt 8)).order=-2 := rfl
theorem knownExt9leading : ((boundedExteriorPalette 2).get (ordinalExt 9)).leading=16 := rfl
theorem knownExt9middle : ((boundedExteriorPalette 2).get (ordinalExt 9)).middle=10 := rfl
theorem knownExt9order : ((boundedExteriorPalette 2).get (ordinalExt 9)).order=-2 := rfl
theorem knownExt10leading : ((boundedExteriorPalette 2).get (ordinalExt 10)).leading=18 := rfl
theorem knownExt10middle : ((boundedExteriorPalette 2).get (ordinalExt 10)).middle=8 := rfl
theorem knownExt10order : ((boundedExteriorPalette 2).get (ordinalExt 10)).order=-2 := rfl
theorem knownExt11leading : ((boundedExteriorPalette 2).get (ordinalExt 11)).leading=20 := rfl
theorem knownExt11middle : ((boundedExteriorPalette 2).get (ordinalExt 11)).middle=6 := rfl
theorem knownExt11order : ((boundedExteriorPalette 2).get (ordinalExt 11)).order=-2 := rfl
theorem knownExt12leading : ((boundedExteriorPalette 2).get (ordinalExt 12)).leading=22 := rfl
theorem knownExt12middle : ((boundedExteriorPalette 2).get (ordinalExt 12)).middle=4 := rfl
theorem knownExt12order : ((boundedExteriorPalette 2).get (ordinalExt 12)).order=-2 := rfl
theorem knownExt13leading : ((boundedExteriorPalette 2).get (ordinalExt 13)).leading=24 := rfl
theorem knownExt13middle : ((boundedExteriorPalette 2).get (ordinalExt 13)).middle=2 := rfl
theorem knownExt13order : ((boundedExteriorPalette 2).get (ordinalExt 13)).order=-2 := rfl
theorem knownExt14leading : ((boundedExteriorPalette 2).get (ordinalExt 14)).leading=26 := rfl
theorem knownExt14middle : ((boundedExteriorPalette 2).get (ordinalExt 14)).middle=0 := rfl
theorem knownExt14order : ((boundedExteriorPalette 2).get (ordinalExt 14)).order=-2 := rfl
theorem knownExt15leading : ((boundedExteriorPalette 2).get (ordinalExt 15)).leading=11 := rfl
theorem knownExt15middle : ((boundedExteriorPalette 2).get (ordinalExt 15)).middle=11 := rfl
theorem knownExt15order : ((boundedExteriorPalette 2).get (ordinalExt 15)).order=-1 := rfl
theorem knownExt16leading : ((boundedExteriorPalette 2).get (ordinalExt 16)).leading=13 := rfl
theorem knownExt16middle : ((boundedExteriorPalette 2).get (ordinalExt 16)).middle=9 := rfl
theorem knownExt16order : ((boundedExteriorPalette 2).get (ordinalExt 16)).order=-1 := rfl
theorem knownExt17leading : ((boundedExteriorPalette 2).get (ordinalExt 17)).leading=15 := rfl
theorem knownExt17middle : ((boundedExteriorPalette 2).get (ordinalExt 17)).middle=7 := rfl
theorem knownExt17order : ((boundedExteriorPalette 2).get (ordinalExt 17)).order=-1 := rfl
theorem knownExt18leading : ((boundedExteriorPalette 2).get (ordinalExt 18)).leading=17 := rfl
theorem knownExt18middle : ((boundedExteriorPalette 2).get (ordinalExt 18)).middle=5 := rfl
theorem knownExt18order : ((boundedExteriorPalette 2).get (ordinalExt 18)).order=-1 := rfl
theorem knownExt19leading : ((boundedExteriorPalette 2).get (ordinalExt 19)).leading=19 := rfl
theorem knownExt19middle : ((boundedExteriorPalette 2).get (ordinalExt 19)).middle=3 := rfl
theorem knownExt19order : ((boundedExteriorPalette 2).get (ordinalExt 19)).order=-1 := rfl
theorem knownExt20leading : ((boundedExteriorPalette 2).get (ordinalExt 20)).leading=21 := rfl
theorem knownExt20middle : ((boundedExteriorPalette 2).get (ordinalExt 20)).middle=1 := rfl
theorem knownExt20order : ((boundedExteriorPalette 2).get (ordinalExt 20)).order=-1 := rfl
theorem knownExt21leading : ((boundedExteriorPalette 2).get (ordinalExt 21)).leading=26 := rfl
theorem knownExt21middle : ((boundedExteriorPalette 2).get (ordinalExt 21)).middle=0 := rfl
theorem knownExt21order : ((boundedExteriorPalette 2).get (ordinalExt 21)).order=-1 := rfl
theorem knownExt22leading : ((boundedExteriorPalette 2).get (ordinalExt 22)).leading=8 := rfl
theorem knownExt22middle : ((boundedExteriorPalette 2).get (ordinalExt 22)).middle=8 := rfl
theorem knownExt22order : ((boundedExteriorPalette 2).get (ordinalExt 22)).order=0 := rfl
theorem knownExt23leading : ((boundedExteriorPalette 2).get (ordinalExt 23)).leading=10 := rfl
theorem knownExt23middle : ((boundedExteriorPalette 2).get (ordinalExt 23)).middle=6 := rfl
theorem knownExt23order : ((boundedExteriorPalette 2).get (ordinalExt 23)).order=0 := rfl
theorem knownExt24leading : ((boundedExteriorPalette 2).get (ordinalExt 24)).leading=12 := rfl
theorem knownExt24middle : ((boundedExteriorPalette 2).get (ordinalExt 24)).middle=4 := rfl
theorem knownExt24order : ((boundedExteriorPalette 2).get (ordinalExt 24)).order=0 := rfl
theorem knownExt25leading : ((boundedExteriorPalette 2).get (ordinalExt 25)).leading=14 := rfl
theorem knownExt25middle : ((boundedExteriorPalette 2).get (ordinalExt 25)).middle=2 := rfl
theorem knownExt25order : ((boundedExteriorPalette 2).get (ordinalExt 25)).order=0 := rfl
theorem knownExt26leading : ((boundedExteriorPalette 2).get (ordinalExt 26)).leading=16 := rfl
theorem knownExt26middle : ((boundedExteriorPalette 2).get (ordinalExt 26)).middle=0 := rfl
theorem knownExt26order : ((boundedExteriorPalette 2).get (ordinalExt 26)).order=0 := rfl
theorem knownExt27leading : ((boundedExteriorPalette 2).get (ordinalExt 27)).leading=6 := rfl
theorem knownExt27middle : ((boundedExteriorPalette 2).get (ordinalExt 27)).middle=10 := rfl
theorem knownExt27order : ((boundedExteriorPalette 2).get (ordinalExt 27)).order=1 := rfl
theorem knownExt28leading : ((boundedExteriorPalette 2).get (ordinalExt 28)).leading=7 := rfl
theorem knownExt28middle : ((boundedExteriorPalette 2).get (ordinalExt 28)).middle=5 := rfl
theorem knownExt28order : ((boundedExteriorPalette 2).get (ordinalExt 28)).order=1 := rfl
theorem knownExt29leading : ((boundedExteriorPalette 2).get (ordinalExt 29)).leading=9 := rfl
theorem knownExt29middle : ((boundedExteriorPalette 2).get (ordinalExt 29)).middle=3 := rfl
theorem knownExt29order : ((boundedExteriorPalette 2).get (ordinalExt 29)).order=1 := rfl
theorem knownExt30leading : ((boundedExteriorPalette 2).get (ordinalExt 30)).leading=11 := rfl
theorem knownExt30middle : ((boundedExteriorPalette 2).get (ordinalExt 30)).middle=1 := rfl
theorem knownExt30order : ((boundedExteriorPalette 2).get (ordinalExt 30)).order=1 := rfl
theorem knownExt31leading : ((boundedExteriorPalette 2).get (ordinalExt 31)).leading=16 := rfl
theorem knownExt31middle : ((boundedExteriorPalette 2).get (ordinalExt 31)).middle=0 := rfl
theorem knownExt31order : ((boundedExteriorPalette 2).get (ordinalExt 31)).order=1 := rfl
theorem knownExt32leading : ((boundedExteriorPalette 2).get (ordinalExt 32)).leading=4 := rfl
theorem knownExt32middle : ((boundedExteriorPalette 2).get (ordinalExt 32)).middle=2 := rfl
theorem knownExt32order : ((boundedExteriorPalette 2).get (ordinalExt 32)).order=2 := rfl
theorem knownExt33leading : ((boundedExteriorPalette 2).get (ordinalExt 33)).leading=6 := rfl
theorem knownExt33middle : ((boundedExteriorPalette 2).get (ordinalExt 33)).middle=0 := rfl
theorem knownExt33order : ((boundedExteriorPalette 2).get (ordinalExt 33)).order=2 := rfl
theorem knownExt34leading : ((boundedExteriorPalette 2).get (ordinalExt 34)).leading=1 := rfl
theorem knownExt34middle : ((boundedExteriorPalette 2).get (ordinalExt 34)).middle=1 := rfl
theorem knownExt34order : ((boundedExteriorPalette 2).get (ordinalExt 34)).order=3 := rfl
theorem knownExt35leading : ((boundedExteriorPalette 2).get (ordinalExt 35)).leading=6 := rfl
theorem knownExt35middle : ((boundedExteriorPalette 2).get (ordinalExt 35)).middle=0 := rfl
theorem knownExt35order : ((boundedExteriorPalette 2).get (ordinalExt 35)).order=3 := rfl
theorem knownExt36leading : ((boundedExteriorPalette 2).get (ordinalExt 36)).leading=0 := rfl
theorem knownExt36middle : ((boundedExteriorPalette 2).get (ordinalExt 36)).middle=0 := rfl
theorem knownExt36order : ((boundedExteriorPalette 2).get (ordinalExt 36)).order=4 := rfl
theorem knownExt37leading : ((boundedExteriorPalette 2).get (ordinalExt 37)).leading=0 := rfl
theorem knownExt37middle : ((boundedExteriorPalette 2).get (ordinalExt 37)).middle=0 := rfl
theorem knownExt37order : ((boundedExteriorPalette 2).get (ordinalExt 37)).order=5 := rfl
theorem knownExt38leading : ((boundedExteriorPalette 2).get (ordinalExt 38)).leading=0 := rfl
theorem knownExt38middle : ((boundedExteriorPalette 2).get (ordinalExt 38)).middle=0 := rfl
theorem knownExt38order : ((boundedExteriorPalette 2).get (ordinalExt 38)).order=6 := rfl
theorem knownExt39leading : ((boundedExteriorPalette 2).get (ordinalExt 39)).leading=0 := rfl
theorem knownExt39middle : ((boundedExteriorPalette 2).get (ordinalExt 39)).middle=0 := rfl
theorem knownExt39order : ((boundedExteriorPalette 2).get (ordinalExt 39)).order=7 := rfl
theorem knownExt40leading : ((boundedExteriorPalette 2).get (ordinalExt 40)).leading=0 := rfl
theorem knownExt40middle : ((boundedExteriorPalette 2).get (ordinalExt 40)).middle=0 := rfl
theorem knownExt40order : ((boundedExteriorPalette 2).get (ordinalExt 40)).order=8 := rfl
def ordinalH (i : Fin 36) : Fin (boundedOriginalPalette 2 .H).length := ⟨i.val,by
  rw [show (boundedOriginalPalette 2 .H).length=36 by decide +kernel]; exact i.isLt⟩
theorem sumOrdinalH {M : Type*} [AddCommMonoid M] (f : Fin (boundedOriginalPalette 2 .H).length → M) :
    (∑ i,f i)=(∑ i : Fin 36,f (ordinalH i)) := by
  apply Fintype.sum_equiv (finCongr (show (boundedOriginalPalette 2 .H).length=36 by decide +kernel))
  intro i; apply congrArg f; apply Fin.ext; rfl

theorem sumOriginalAtH (P : PackedInput 2) :
    (∑ i, P.nodeColumn (nodeKindOfIndex (0 : Fin 3)) i) =
      (∑ i, P.nodeColumn .H i) := rfl

theorem knownH0leading : ((boundedOriginalPalette 2 .H).get (ordinalH 0)).leading=13 := rfl
theorem knownH0middle : ((boundedOriginalPalette 2 .H).get (ordinalH 0)).middle=14 := rfl
theorem knownH0order : ((boundedOriginalPalette 2 .H).get (ordinalH 0)).order=-2 := rfl
theorem knownH1leading : ((boundedOriginalPalette 2 .H).get (ordinalH 1)).leading=15 := rfl
theorem knownH1middle : ((boundedOriginalPalette 2 .H).get (ordinalH 1)).middle=12 := rfl
theorem knownH1order : ((boundedOriginalPalette 2 .H).get (ordinalH 1)).order=-2 := rfl
theorem knownH2leading : ((boundedOriginalPalette 2 .H).get (ordinalH 2)).leading=17 := rfl
theorem knownH2middle : ((boundedOriginalPalette 2 .H).get (ordinalH 2)).middle=10 := rfl
theorem knownH2order : ((boundedOriginalPalette 2 .H).get (ordinalH 2)).order=-2 := rfl
theorem knownH3leading : ((boundedOriginalPalette 2 .H).get (ordinalH 3)).leading=19 := rfl
theorem knownH3middle : ((boundedOriginalPalette 2 .H).get (ordinalH 3)).middle=8 := rfl
theorem knownH3order : ((boundedOriginalPalette 2 .H).get (ordinalH 3)).order=-2 := rfl
theorem knownH4leading : ((boundedOriginalPalette 2 .H).get (ordinalH 4)).leading=21 := rfl
theorem knownH4middle : ((boundedOriginalPalette 2 .H).get (ordinalH 4)).middle=6 := rfl
theorem knownH4order : ((boundedOriginalPalette 2 .H).get (ordinalH 4)).order=-2 := rfl
theorem knownH5leading : ((boundedOriginalPalette 2 .H).get (ordinalH 5)).leading=23 := rfl
theorem knownH5middle : ((boundedOriginalPalette 2 .H).get (ordinalH 5)).middle=4 := rfl
theorem knownH5order : ((boundedOriginalPalette 2 .H).get (ordinalH 5)).order=-2 := rfl
theorem knownH6leading : ((boundedOriginalPalette 2 .H).get (ordinalH 6)).leading=25 := rfl
theorem knownH6middle : ((boundedOriginalPalette 2 .H).get (ordinalH 6)).middle=2 := rfl
theorem knownH6order : ((boundedOriginalPalette 2 .H).get (ordinalH 6)).order=-2 := rfl
theorem knownH7leading : ((boundedOriginalPalette 2 .H).get (ordinalH 7)).leading=27 := rfl
theorem knownH7middle : ((boundedOriginalPalette 2 .H).get (ordinalH 7)).middle=0 := rfl
theorem knownH7order : ((boundedOriginalPalette 2 .H).get (ordinalH 7)).order=-2 := rfl
theorem knownH8leading : ((boundedOriginalPalette 2 .H).get (ordinalH 8)).leading=12 := rfl
theorem knownH8middle : ((boundedOriginalPalette 2 .H).get (ordinalH 8)).middle=11 := rfl
theorem knownH8order : ((boundedOriginalPalette 2 .H).get (ordinalH 8)).order=-1 := rfl
theorem knownH9leading : ((boundedOriginalPalette 2 .H).get (ordinalH 9)).leading=14 := rfl
theorem knownH9middle : ((boundedOriginalPalette 2 .H).get (ordinalH 9)).middle=9 := rfl
theorem knownH9order : ((boundedOriginalPalette 2 .H).get (ordinalH 9)).order=-1 := rfl
theorem knownH10leading : ((boundedOriginalPalette 2 .H).get (ordinalH 10)).leading=16 := rfl
theorem knownH10middle : ((boundedOriginalPalette 2 .H).get (ordinalH 10)).middle=7 := rfl
theorem knownH10order : ((boundedOriginalPalette 2 .H).get (ordinalH 10)).order=-1 := rfl
theorem knownH11leading : ((boundedOriginalPalette 2 .H).get (ordinalH 11)).leading=18 := rfl
theorem knownH11middle : ((boundedOriginalPalette 2 .H).get (ordinalH 11)).middle=5 := rfl
theorem knownH11order : ((boundedOriginalPalette 2 .H).get (ordinalH 11)).order=-1 := rfl
theorem knownH12leading : ((boundedOriginalPalette 2 .H).get (ordinalH 12)).leading=20 := rfl
theorem knownH12middle : ((boundedOriginalPalette 2 .H).get (ordinalH 12)).middle=3 := rfl
theorem knownH12order : ((boundedOriginalPalette 2 .H).get (ordinalH 12)).order=-1 := rfl
theorem knownH13leading : ((boundedOriginalPalette 2 .H).get (ordinalH 13)).leading=22 := rfl
theorem knownH13middle : ((boundedOriginalPalette 2 .H).get (ordinalH 13)).middle=1 := rfl
theorem knownH13order : ((boundedOriginalPalette 2 .H).get (ordinalH 13)).order=-1 := rfl
theorem knownH14leading : ((boundedOriginalPalette 2 .H).get (ordinalH 14)).leading=9 := rfl
theorem knownH14middle : ((boundedOriginalPalette 2 .H).get (ordinalH 14)).middle=8 := rfl
theorem knownH14order : ((boundedOriginalPalette 2 .H).get (ordinalH 14)).order=0 := rfl
theorem knownH15leading : ((boundedOriginalPalette 2 .H).get (ordinalH 15)).leading=11 := rfl
theorem knownH15middle : ((boundedOriginalPalette 2 .H).get (ordinalH 15)).middle=6 := rfl
theorem knownH15order : ((boundedOriginalPalette 2 .H).get (ordinalH 15)).order=0 := rfl
theorem knownH16leading : ((boundedOriginalPalette 2 .H).get (ordinalH 16)).leading=13 := rfl
theorem knownH16middle : ((boundedOriginalPalette 2 .H).get (ordinalH 16)).middle=4 := rfl
theorem knownH16order : ((boundedOriginalPalette 2 .H).get (ordinalH 16)).order=0 := rfl
theorem knownH17leading : ((boundedOriginalPalette 2 .H).get (ordinalH 17)).leading=15 := rfl
theorem knownH17middle : ((boundedOriginalPalette 2 .H).get (ordinalH 17)).middle=2 := rfl
theorem knownH17order : ((boundedOriginalPalette 2 .H).get (ordinalH 17)).order=0 := rfl
theorem knownH18leading : ((boundedOriginalPalette 2 .H).get (ordinalH 18)).leading=17 := rfl
theorem knownH18middle : ((boundedOriginalPalette 2 .H).get (ordinalH 18)).middle=0 := rfl
theorem knownH18order : ((boundedOriginalPalette 2 .H).get (ordinalH 18)).order=0 := rfl
theorem knownH19leading : ((boundedOriginalPalette 2 .H).get (ordinalH 19)).leading=6 := rfl
theorem knownH19middle : ((boundedOriginalPalette 2 .H).get (ordinalH 19)).middle=7 := rfl
theorem knownH19order : ((boundedOriginalPalette 2 .H).get (ordinalH 19)).order=1 := rfl
theorem knownH20leading : ((boundedOriginalPalette 2 .H).get (ordinalH 20)).leading=8 := rfl
theorem knownH20middle : ((boundedOriginalPalette 2 .H).get (ordinalH 20)).middle=5 := rfl
theorem knownH20order : ((boundedOriginalPalette 2 .H).get (ordinalH 20)).order=1 := rfl
theorem knownH21leading : ((boundedOriginalPalette 2 .H).get (ordinalH 21)).leading=10 := rfl
theorem knownH21middle : ((boundedOriginalPalette 2 .H).get (ordinalH 21)).middle=3 := rfl
theorem knownH21order : ((boundedOriginalPalette 2 .H).get (ordinalH 21)).order=1 := rfl
theorem knownH22leading : ((boundedOriginalPalette 2 .H).get (ordinalH 22)).leading=12 := rfl
theorem knownH22middle : ((boundedOriginalPalette 2 .H).get (ordinalH 22)).middle=1 := rfl
theorem knownH22order : ((boundedOriginalPalette 2 .H).get (ordinalH 22)).order=1 := rfl
theorem knownH23leading : ((boundedOriginalPalette 2 .H).get (ordinalH 23)).leading=31 := rfl
theorem knownH23middle : ((boundedOriginalPalette 2 .H).get (ordinalH 23)).middle=0 := rfl
theorem knownH23order : ((boundedOriginalPalette 2 .H).get (ordinalH 23)).order=1 := rfl
theorem knownH24leading : ((boundedOriginalPalette 2 .H).get (ordinalH 24)).leading=3 := rfl
theorem knownH24middle : ((boundedOriginalPalette 2 .H).get (ordinalH 24)).middle=4 := rfl
theorem knownH24order : ((boundedOriginalPalette 2 .H).get (ordinalH 24)).order=2 := rfl
theorem knownH25leading : ((boundedOriginalPalette 2 .H).get (ordinalH 25)).leading=5 := rfl
theorem knownH25middle : ((boundedOriginalPalette 2 .H).get (ordinalH 25)).middle=2 := rfl
theorem knownH25order : ((boundedOriginalPalette 2 .H).get (ordinalH 25)).order=2 := rfl
theorem knownH26leading : ((boundedOriginalPalette 2 .H).get (ordinalH 26)).leading=7 := rfl
theorem knownH26middle : ((boundedOriginalPalette 2 .H).get (ordinalH 26)).middle=0 := rfl
theorem knownH26order : ((boundedOriginalPalette 2 .H).get (ordinalH 26)).order=2 := rfl
theorem knownH27leading : ((boundedOriginalPalette 2 .H).get (ordinalH 27)).leading=2 := rfl
theorem knownH27middle : ((boundedOriginalPalette 2 .H).get (ordinalH 27)).middle=1 := rfl
theorem knownH27order : ((boundedOriginalPalette 2 .H).get (ordinalH 27)).order=3 := rfl
theorem knownH28leading : ((boundedOriginalPalette 2 .H).get (ordinalH 28)).leading=27 := rfl
theorem knownH28middle : ((boundedOriginalPalette 2 .H).get (ordinalH 28)).middle=0 := rfl
theorem knownH28order : ((boundedOriginalPalette 2 .H).get (ordinalH 28)).order=3 := rfl
theorem knownH29leading : ((boundedOriginalPalette 2 .H).get (ordinalH 29)).leading=1 := rfl
theorem knownH29middle : ((boundedOriginalPalette 2 .H).get (ordinalH 29)).middle=0 := rfl
theorem knownH29order : ((boundedOriginalPalette 2 .H).get (ordinalH 29)).order=4 := rfl
theorem knownH30leading : ((boundedOriginalPalette 2 .H).get (ordinalH 30)).leading=0 := rfl
theorem knownH30middle : ((boundedOriginalPalette 2 .H).get (ordinalH 30)).middle=1 := rfl
theorem knownH30order : ((boundedOriginalPalette 2 .H).get (ordinalH 30)).order=5 := rfl
theorem knownH31leading : ((boundedOriginalPalette 2 .H).get (ordinalH 31)).leading=23 := rfl
theorem knownH31middle : ((boundedOriginalPalette 2 .H).get (ordinalH 31)).middle=0 := rfl
theorem knownH31order : ((boundedOriginalPalette 2 .H).get (ordinalH 31)).order=5 := rfl
theorem knownH32leading : ((boundedOriginalPalette 2 .H).get (ordinalH 32)).leading=1 := rfl
theorem knownH32middle : ((boundedOriginalPalette 2 .H).get (ordinalH 32)).middle=0 := rfl
theorem knownH32order : ((boundedOriginalPalette 2 .H).get (ordinalH 32)).order=6 := rfl
theorem knownH33leading : ((boundedOriginalPalette 2 .H).get (ordinalH 33)).leading=0 := rfl
theorem knownH33middle : ((boundedOriginalPalette 2 .H).get (ordinalH 33)).middle=1 := rfl
theorem knownH33order : ((boundedOriginalPalette 2 .H).get (ordinalH 33)).order=7 := rfl
theorem knownH34leading : ((boundedOriginalPalette 2 .H).get (ordinalH 34)).leading=19 := rfl
theorem knownH34middle : ((boundedOriginalPalette 2 .H).get (ordinalH 34)).middle=0 := rfl
theorem knownH34order : ((boundedOriginalPalette 2 .H).get (ordinalH 34)).order=7 := rfl
theorem knownH35leading : ((boundedOriginalPalette 2 .H).get (ordinalH 35)).leading=1 := rfl
theorem knownH35middle : ((boundedOriginalPalette 2 .H).get (ordinalH 35)).middle=0 := rfl
theorem knownH35order : ((boundedOriginalPalette 2 .H).get (ordinalH 35)).order=8 := rfl
def ordinalT (i : Fin 39) : Fin (boundedOriginalPalette 2 .T).length := ⟨i.val,by
  rw [show (boundedOriginalPalette 2 .T).length=39 by decide +kernel]; exact i.isLt⟩
theorem sumOrdinalT {M : Type*} [AddCommMonoid M] (f : Fin (boundedOriginalPalette 2 .T).length → M) :
    (∑ i,f i)=(∑ i : Fin 39,f (ordinalT i)) := by
  apply Fintype.sum_equiv (finCongr (show (boundedOriginalPalette 2 .T).length=39 by decide +kernel))
  intro i; apply congrArg f; apply Fin.ext; rfl

theorem sumOriginalAtT (P : PackedInput 2) :
    (∑ i, P.nodeColumn (nodeKindOfIndex (1 : Fin 3)) i) =
      (∑ i, P.nodeColumn .T i) := rfl

theorem knownT0leading : ((boundedOriginalPalette 2 .T).get (ordinalT 0)).leading=16 := rfl
theorem knownT0middle : ((boundedOriginalPalette 2 .T).get (ordinalT 0)).middle=13 := rfl
theorem knownT0order : ((boundedOriginalPalette 2 .T).get (ordinalT 0)).order=-3 := rfl
theorem knownT1leading : ((boundedOriginalPalette 2 .T).get (ordinalT 1)).leading=18 := rfl
theorem knownT1middle : ((boundedOriginalPalette 2 .T).get (ordinalT 1)).middle=11 := rfl
theorem knownT1order : ((boundedOriginalPalette 2 .T).get (ordinalT 1)).order=-3 := rfl
theorem knownT2leading : ((boundedOriginalPalette 2 .T).get (ordinalT 2)).leading=20 := rfl
theorem knownT2middle : ((boundedOriginalPalette 2 .T).get (ordinalT 2)).middle=9 := rfl
theorem knownT2order : ((boundedOriginalPalette 2 .T).get (ordinalT 2)).order=-3 := rfl
theorem knownT3leading : ((boundedOriginalPalette 2 .T).get (ordinalT 3)).leading=22 := rfl
theorem knownT3middle : ((boundedOriginalPalette 2 .T).get (ordinalT 3)).middle=7 := rfl
theorem knownT3order : ((boundedOriginalPalette 2 .T).get (ordinalT 3)).order=-3 := rfl
theorem knownT4leading : ((boundedOriginalPalette 2 .T).get (ordinalT 4)).leading=24 := rfl
theorem knownT4middle : ((boundedOriginalPalette 2 .T).get (ordinalT 4)).middle=5 := rfl
theorem knownT4order : ((boundedOriginalPalette 2 .T).get (ordinalT 4)).order=-3 := rfl
theorem knownT5leading : ((boundedOriginalPalette 2 .T).get (ordinalT 5)).leading=26 := rfl
theorem knownT5middle : ((boundedOriginalPalette 2 .T).get (ordinalT 5)).middle=3 := rfl
theorem knownT5order : ((boundedOriginalPalette 2 .T).get (ordinalT 5)).order=-3 := rfl
theorem knownT6leading : ((boundedOriginalPalette 2 .T).get (ordinalT 6)).leading=28 := rfl
theorem knownT6middle : ((boundedOriginalPalette 2 .T).get (ordinalT 6)).middle=1 := rfl
theorem knownT6order : ((boundedOriginalPalette 2 .T).get (ordinalT 6)).order=-3 := rfl
theorem knownT7leading : ((boundedOriginalPalette 2 .T).get (ordinalT 7)).leading=30 := rfl
theorem knownT7middle : ((boundedOriginalPalette 2 .T).get (ordinalT 7)).middle=-1 := rfl
theorem knownT7order : ((boundedOriginalPalette 2 .T).get (ordinalT 7)).order=-3 := rfl
theorem knownT8leading : ((boundedOriginalPalette 2 .T).get (ordinalT 8)).leading=13 := rfl
theorem knownT8middle : ((boundedOriginalPalette 2 .T).get (ordinalT 8)).middle=10 := rfl
theorem knownT8order : ((boundedOriginalPalette 2 .T).get (ordinalT 8)).order=-2 := rfl
theorem knownT9leading : ((boundedOriginalPalette 2 .T).get (ordinalT 9)).leading=15 := rfl
theorem knownT9middle : ((boundedOriginalPalette 2 .T).get (ordinalT 9)).middle=8 := rfl
theorem knownT9order : ((boundedOriginalPalette 2 .T).get (ordinalT 9)).order=-2 := rfl
theorem knownT10leading : ((boundedOriginalPalette 2 .T).get (ordinalT 10)).leading=17 := rfl
theorem knownT10middle : ((boundedOriginalPalette 2 .T).get (ordinalT 10)).middle=6 := rfl
theorem knownT10order : ((boundedOriginalPalette 2 .T).get (ordinalT 10)).order=-2 := rfl
theorem knownT11leading : ((boundedOriginalPalette 2 .T).get (ordinalT 11)).leading=19 := rfl
theorem knownT11middle : ((boundedOriginalPalette 2 .T).get (ordinalT 11)).middle=4 := rfl
theorem knownT11order : ((boundedOriginalPalette 2 .T).get (ordinalT 11)).order=-2 := rfl
theorem knownT12leading : ((boundedOriginalPalette 2 .T).get (ordinalT 12)).leading=21 := rfl
theorem knownT12middle : ((boundedOriginalPalette 2 .T).get (ordinalT 12)).middle=2 := rfl
theorem knownT12order : ((boundedOriginalPalette 2 .T).get (ordinalT 12)).order=-2 := rfl
theorem knownT13leading : ((boundedOriginalPalette 2 .T).get (ordinalT 13)).leading=23 := rfl
theorem knownT13middle : ((boundedOriginalPalette 2 .T).get (ordinalT 13)).middle=0 := rfl
theorem knownT13order : ((boundedOriginalPalette 2 .T).get (ordinalT 13)).order=-2 := rfl
theorem knownT14leading : ((boundedOriginalPalette 2 .T).get (ordinalT 14)).leading=10 := rfl
theorem knownT14middle : ((boundedOriginalPalette 2 .T).get (ordinalT 14)).middle=9 := rfl
theorem knownT14order : ((boundedOriginalPalette 2 .T).get (ordinalT 14)).order=-1 := rfl
theorem knownT15leading : ((boundedOriginalPalette 2 .T).get (ordinalT 15)).leading=12 := rfl
theorem knownT15middle : ((boundedOriginalPalette 2 .T).get (ordinalT 15)).middle=7 := rfl
theorem knownT15order : ((boundedOriginalPalette 2 .T).get (ordinalT 15)).order=-1 := rfl
theorem knownT16leading : ((boundedOriginalPalette 2 .T).get (ordinalT 16)).leading=14 := rfl
theorem knownT16middle : ((boundedOriginalPalette 2 .T).get (ordinalT 16)).middle=5 := rfl
theorem knownT16order : ((boundedOriginalPalette 2 .T).get (ordinalT 16)).order=-1 := rfl
theorem knownT17leading : ((boundedOriginalPalette 2 .T).get (ordinalT 17)).leading=16 := rfl
theorem knownT17middle : ((boundedOriginalPalette 2 .T).get (ordinalT 17)).middle=3 := rfl
theorem knownT17order : ((boundedOriginalPalette 2 .T).get (ordinalT 17)).order=-1 := rfl
theorem knownT18leading : ((boundedOriginalPalette 2 .T).get (ordinalT 18)).leading=18 := rfl
theorem knownT18middle : ((boundedOriginalPalette 2 .T).get (ordinalT 18)).middle=1 := rfl
theorem knownT18order : ((boundedOriginalPalette 2 .T).get (ordinalT 18)).order=-1 := rfl
theorem knownT19leading : ((boundedOriginalPalette 2 .T).get (ordinalT 19)).leading=20 := rfl
theorem knownT19middle : ((boundedOriginalPalette 2 .T).get (ordinalT 19)).middle=-1 := rfl
theorem knownT19order : ((boundedOriginalPalette 2 .T).get (ordinalT 19)).order=-1 := rfl
theorem knownT20leading : ((boundedOriginalPalette 2 .T).get (ordinalT 20)).leading=7 := rfl
theorem knownT20middle : ((boundedOriginalPalette 2 .T).get (ordinalT 20)).middle=6 := rfl
theorem knownT20order : ((boundedOriginalPalette 2 .T).get (ordinalT 20)).order=0 := rfl
theorem knownT21leading : ((boundedOriginalPalette 2 .T).get (ordinalT 21)).leading=9 := rfl
theorem knownT21middle : ((boundedOriginalPalette 2 .T).get (ordinalT 21)).middle=4 := rfl
theorem knownT21order : ((boundedOriginalPalette 2 .T).get (ordinalT 21)).order=0 := rfl
theorem knownT22leading : ((boundedOriginalPalette 2 .T).get (ordinalT 22)).leading=11 := rfl
theorem knownT22middle : ((boundedOriginalPalette 2 .T).get (ordinalT 22)).middle=2 := rfl
theorem knownT22order : ((boundedOriginalPalette 2 .T).get (ordinalT 22)).order=0 := rfl
theorem knownT23leading : ((boundedOriginalPalette 2 .T).get (ordinalT 23)).leading=13 := rfl
theorem knownT23middle : ((boundedOriginalPalette 2 .T).get (ordinalT 23)).middle=0 := rfl
theorem knownT23order : ((boundedOriginalPalette 2 .T).get (ordinalT 23)).order=0 := rfl
theorem knownT24leading : ((boundedOriginalPalette 2 .T).get (ordinalT 24)).leading=32 := rfl
theorem knownT24middle : ((boundedOriginalPalette 2 .T).get (ordinalT 24)).middle=-1 := rfl
theorem knownT24order : ((boundedOriginalPalette 2 .T).get (ordinalT 24)).order=0 := rfl
theorem knownT25leading : ((boundedOriginalPalette 2 .T).get (ordinalT 25)).leading=6 := rfl
theorem knownT25middle : ((boundedOriginalPalette 2 .T).get (ordinalT 25)).middle=3 := rfl
theorem knownT25order : ((boundedOriginalPalette 2 .T).get (ordinalT 25)).order=1 := rfl
theorem knownT26leading : ((boundedOriginalPalette 2 .T).get (ordinalT 26)).leading=8 := rfl
theorem knownT26middle : ((boundedOriginalPalette 2 .T).get (ordinalT 26)).middle=1 := rfl
theorem knownT26order : ((boundedOriginalPalette 2 .T).get (ordinalT 26)).order=1 := rfl
theorem knownT27leading : ((boundedOriginalPalette 2 .T).get (ordinalT 27)).leading=10 := rfl
theorem knownT27middle : ((boundedOriginalPalette 2 .T).get (ordinalT 27)).middle=-1 := rfl
theorem knownT27order : ((boundedOriginalPalette 2 .T).get (ordinalT 27)).order=1 := rfl
theorem knownT28leading : ((boundedOriginalPalette 2 .T).get (ordinalT 28)).leading=3 := rfl
theorem knownT28middle : ((boundedOriginalPalette 2 .T).get (ordinalT 28)).middle=0 := rfl
theorem knownT28order : ((boundedOriginalPalette 2 .T).get (ordinalT 28)).order=2 := rfl
theorem knownT29leading : ((boundedOriginalPalette 2 .T).get (ordinalT 29)).leading=28 := rfl
theorem knownT29middle : ((boundedOriginalPalette 2 .T).get (ordinalT 29)).middle=-1 := rfl
theorem knownT29order : ((boundedOriginalPalette 2 .T).get (ordinalT 29)).order=2 := rfl
theorem knownT30leading : ((boundedOriginalPalette 2 .T).get (ordinalT 30)).leading=0 := rfl
theorem knownT30middle : ((boundedOriginalPalette 2 .T).get (ordinalT 30)).middle=-1 := rfl
theorem knownT30order : ((boundedOriginalPalette 2 .T).get (ordinalT 30)).order=3 := rfl
theorem knownT31leading : ((boundedOriginalPalette 2 .T).get (ordinalT 31)).leading=1 := rfl
theorem knownT31middle : ((boundedOriginalPalette 2 .T).get (ordinalT 31)).middle=0 := rfl
theorem knownT31order : ((boundedOriginalPalette 2 .T).get (ordinalT 31)).order=4 := rfl
theorem knownT32leading : ((boundedOriginalPalette 2 .T).get (ordinalT 32)).leading=24 := rfl
theorem knownT32middle : ((boundedOriginalPalette 2 .T).get (ordinalT 32)).middle=-1 := rfl
theorem knownT32order : ((boundedOriginalPalette 2 .T).get (ordinalT 32)).order=4 := rfl
theorem knownT33leading : ((boundedOriginalPalette 2 .T).get (ordinalT 33)).leading=0 := rfl
theorem knownT33middle : ((boundedOriginalPalette 2 .T).get (ordinalT 33)).middle=-1 := rfl
theorem knownT33order : ((boundedOriginalPalette 2 .T).get (ordinalT 33)).order=5 := rfl
theorem knownT34leading : ((boundedOriginalPalette 2 .T).get (ordinalT 34)).leading=1 := rfl
theorem knownT34middle : ((boundedOriginalPalette 2 .T).get (ordinalT 34)).middle=0 := rfl
theorem knownT34order : ((boundedOriginalPalette 2 .T).get (ordinalT 34)).order=6 := rfl
theorem knownT35leading : ((boundedOriginalPalette 2 .T).get (ordinalT 35)).leading=20 := rfl
theorem knownT35middle : ((boundedOriginalPalette 2 .T).get (ordinalT 35)).middle=-1 := rfl
theorem knownT35order : ((boundedOriginalPalette 2 .T).get (ordinalT 35)).order=6 := rfl
theorem knownT36leading : ((boundedOriginalPalette 2 .T).get (ordinalT 36)).leading=0 := rfl
theorem knownT36middle : ((boundedOriginalPalette 2 .T).get (ordinalT 36)).middle=-1 := rfl
theorem knownT36order : ((boundedOriginalPalette 2 .T).get (ordinalT 36)).order=7 := rfl
theorem knownT37leading : ((boundedOriginalPalette 2 .T).get (ordinalT 37)).leading=1 := rfl
theorem knownT37middle : ((boundedOriginalPalette 2 .T).get (ordinalT 37)).middle=0 := rfl
theorem knownT37order : ((boundedOriginalPalette 2 .T).get (ordinalT 37)).order=8 := rfl
theorem knownT38leading : ((boundedOriginalPalette 2 .T).get (ordinalT 38)).leading=16 := rfl
theorem knownT38middle : ((boundedOriginalPalette 2 .T).get (ordinalT 38)).middle=-1 := rfl
theorem knownT38order : ((boundedOriginalPalette 2 .T).get (ordinalT 38)).order=8 := rfl
def ordinalB (i : Fin 38) : Fin (boundedOriginalPalette 2 .B).length := ⟨i.val,by
  rw [show (boundedOriginalPalette 2 .B).length=38 by decide +kernel]; exact i.isLt⟩
theorem sumOrdinalB {M : Type*} [AddCommMonoid M] (f : Fin (boundedOriginalPalette 2 .B).length → M) :
    (∑ i,f i)=(∑ i : Fin 38,f (ordinalB i)) := by
  apply Fintype.sum_equiv (finCongr (show (boundedOriginalPalette 2 .B).length=38 by decide +kernel))
  intro i; apply congrArg f; apply Fin.ext; rfl

theorem sumOriginalAtB (P : PackedInput 2) :
    (∑ i, P.nodeColumn (nodeKindOfIndex (2 : Fin 3)) i) =
      (∑ i, P.nodeColumn .B i) := rfl

theorem knownB0leading : ((boundedOriginalPalette 2 .B).get (ordinalB 0)).leading=14 := rfl
theorem knownB0middle : ((boundedOriginalPalette 2 .B).get (ordinalB 0)).middle=13 := rfl
theorem knownB0order : ((boundedOriginalPalette 2 .B).get (ordinalB 0)).order=-3 := rfl
theorem knownB1leading : ((boundedOriginalPalette 2 .B).get (ordinalB 1)).leading=16 := rfl
theorem knownB1middle : ((boundedOriginalPalette 2 .B).get (ordinalB 1)).middle=11 := rfl
theorem knownB1order : ((boundedOriginalPalette 2 .B).get (ordinalB 1)).order=-3 := rfl
theorem knownB2leading : ((boundedOriginalPalette 2 .B).get (ordinalB 2)).leading=18 := rfl
theorem knownB2middle : ((boundedOriginalPalette 2 .B).get (ordinalB 2)).middle=9 := rfl
theorem knownB2order : ((boundedOriginalPalette 2 .B).get (ordinalB 2)).order=-3 := rfl
theorem knownB3leading : ((boundedOriginalPalette 2 .B).get (ordinalB 3)).leading=20 := rfl
theorem knownB3middle : ((boundedOriginalPalette 2 .B).get (ordinalB 3)).middle=7 := rfl
theorem knownB3order : ((boundedOriginalPalette 2 .B).get (ordinalB 3)).order=-3 := rfl
theorem knownB4leading : ((boundedOriginalPalette 2 .B).get (ordinalB 4)).leading=22 := rfl
theorem knownB4middle : ((boundedOriginalPalette 2 .B).get (ordinalB 4)).middle=5 := rfl
theorem knownB4order : ((boundedOriginalPalette 2 .B).get (ordinalB 4)).order=-3 := rfl
theorem knownB5leading : ((boundedOriginalPalette 2 .B).get (ordinalB 5)).leading=24 := rfl
theorem knownB5middle : ((boundedOriginalPalette 2 .B).get (ordinalB 5)).middle=3 := rfl
theorem knownB5order : ((boundedOriginalPalette 2 .B).get (ordinalB 5)).order=-3 := rfl
theorem knownB6leading : ((boundedOriginalPalette 2 .B).get (ordinalB 6)).leading=26 := rfl
theorem knownB6middle : ((boundedOriginalPalette 2 .B).get (ordinalB 6)).middle=1 := rfl
theorem knownB6order : ((boundedOriginalPalette 2 .B).get (ordinalB 6)).order=-3 := rfl
theorem knownB7leading : ((boundedOriginalPalette 2 .B).get (ordinalB 7)).leading=28 := rfl
theorem knownB7middle : ((boundedOriginalPalette 2 .B).get (ordinalB 7)).middle=-1 := rfl
theorem knownB7order : ((boundedOriginalPalette 2 .B).get (ordinalB 7)).order=-3 := rfl
theorem knownB8leading : ((boundedOriginalPalette 2 .B).get (ordinalB 8)).leading=13 := rfl
theorem knownB8middle : ((boundedOriginalPalette 2 .B).get (ordinalB 8)).middle=10 := rfl
theorem knownB8order : ((boundedOriginalPalette 2 .B).get (ordinalB 8)).order=-2 := rfl
theorem knownB9leading : ((boundedOriginalPalette 2 .B).get (ordinalB 9)).leading=15 := rfl
theorem knownB9middle : ((boundedOriginalPalette 2 .B).get (ordinalB 9)).middle=8 := rfl
theorem knownB9order : ((boundedOriginalPalette 2 .B).get (ordinalB 9)).order=-2 := rfl
theorem knownB10leading : ((boundedOriginalPalette 2 .B).get (ordinalB 10)).leading=17 := rfl
theorem knownB10middle : ((boundedOriginalPalette 2 .B).get (ordinalB 10)).middle=6 := rfl
theorem knownB10order : ((boundedOriginalPalette 2 .B).get (ordinalB 10)).order=-2 := rfl
theorem knownB11leading : ((boundedOriginalPalette 2 .B).get (ordinalB 11)).leading=19 := rfl
theorem knownB11middle : ((boundedOriginalPalette 2 .B).get (ordinalB 11)).middle=4 := rfl
theorem knownB11order : ((boundedOriginalPalette 2 .B).get (ordinalB 11)).order=-2 := rfl
theorem knownB12leading : ((boundedOriginalPalette 2 .B).get (ordinalB 12)).leading=21 := rfl
theorem knownB12middle : ((boundedOriginalPalette 2 .B).get (ordinalB 12)).middle=2 := rfl
theorem knownB12order : ((boundedOriginalPalette 2 .B).get (ordinalB 12)).order=-2 := rfl
theorem knownB13leading : ((boundedOriginalPalette 2 .B).get (ordinalB 13)).leading=23 := rfl
theorem knownB13middle : ((boundedOriginalPalette 2 .B).get (ordinalB 13)).middle=0 := rfl
theorem knownB13order : ((boundedOriginalPalette 2 .B).get (ordinalB 13)).order=-2 := rfl
theorem knownB14leading : ((boundedOriginalPalette 2 .B).get (ordinalB 14)).leading=10 := rfl
theorem knownB14middle : ((boundedOriginalPalette 2 .B).get (ordinalB 14)).middle=7 := rfl
theorem knownB14order : ((boundedOriginalPalette 2 .B).get (ordinalB 14)).order=-1 := rfl
theorem knownB15leading : ((boundedOriginalPalette 2 .B).get (ordinalB 15)).leading=12 := rfl
theorem knownB15middle : ((boundedOriginalPalette 2 .B).get (ordinalB 15)).middle=5 := rfl
theorem knownB15order : ((boundedOriginalPalette 2 .B).get (ordinalB 15)).order=-1 := rfl
theorem knownB16leading : ((boundedOriginalPalette 2 .B).get (ordinalB 16)).leading=14 := rfl
theorem knownB16middle : ((boundedOriginalPalette 2 .B).get (ordinalB 16)).middle=3 := rfl
theorem knownB16order : ((boundedOriginalPalette 2 .B).get (ordinalB 16)).order=-1 := rfl
theorem knownB17leading : ((boundedOriginalPalette 2 .B).get (ordinalB 17)).leading=16 := rfl
theorem knownB17middle : ((boundedOriginalPalette 2 .B).get (ordinalB 17)).middle=1 := rfl
theorem knownB17order : ((boundedOriginalPalette 2 .B).get (ordinalB 17)).order=-1 := rfl
theorem knownB18leading : ((boundedOriginalPalette 2 .B).get (ordinalB 18)).leading=18 := rfl
theorem knownB18middle : ((boundedOriginalPalette 2 .B).get (ordinalB 18)).middle=-1 := rfl
theorem knownB18order : ((boundedOriginalPalette 2 .B).get (ordinalB 18)).order=-1 := rfl
theorem knownB19leading : ((boundedOriginalPalette 2 .B).get (ordinalB 19)).leading=7 := rfl
theorem knownB19middle : ((boundedOriginalPalette 2 .B).get (ordinalB 19)).middle=6 := rfl
theorem knownB19order : ((boundedOriginalPalette 2 .B).get (ordinalB 19)).order=0 := rfl
theorem knownB20leading : ((boundedOriginalPalette 2 .B).get (ordinalB 20)).leading=9 := rfl
theorem knownB20middle : ((boundedOriginalPalette 2 .B).get (ordinalB 20)).middle=4 := rfl
theorem knownB20order : ((boundedOriginalPalette 2 .B).get (ordinalB 20)).order=0 := rfl
theorem knownB21leading : ((boundedOriginalPalette 2 .B).get (ordinalB 21)).leading=11 := rfl
theorem knownB21middle : ((boundedOriginalPalette 2 .B).get (ordinalB 21)).middle=2 := rfl
theorem knownB21order : ((boundedOriginalPalette 2 .B).get (ordinalB 21)).order=0 := rfl
theorem knownB22leading : ((boundedOriginalPalette 2 .B).get (ordinalB 22)).leading=13 := rfl
theorem knownB22middle : ((boundedOriginalPalette 2 .B).get (ordinalB 22)).middle=0 := rfl
theorem knownB22order : ((boundedOriginalPalette 2 .B).get (ordinalB 22)).order=0 := rfl
theorem knownB23leading : ((boundedOriginalPalette 2 .B).get (ordinalB 23)).leading=32 := rfl
theorem knownB23middle : ((boundedOriginalPalette 2 .B).get (ordinalB 23)).middle=-1 := rfl
theorem knownB23order : ((boundedOriginalPalette 2 .B).get (ordinalB 23)).order=0 := rfl
theorem knownB24leading : ((boundedOriginalPalette 2 .B).get (ordinalB 24)).leading=4 := rfl
theorem knownB24middle : ((boundedOriginalPalette 2 .B).get (ordinalB 24)).middle=3 := rfl
theorem knownB24order : ((boundedOriginalPalette 2 .B).get (ordinalB 24)).order=1 := rfl
theorem knownB25leading : ((boundedOriginalPalette 2 .B).get (ordinalB 25)).leading=6 := rfl
theorem knownB25middle : ((boundedOriginalPalette 2 .B).get (ordinalB 25)).middle=1 := rfl
theorem knownB25order : ((boundedOriginalPalette 2 .B).get (ordinalB 25)).order=1 := rfl
theorem knownB26leading : ((boundedOriginalPalette 2 .B).get (ordinalB 26)).leading=8 := rfl
theorem knownB26middle : ((boundedOriginalPalette 2 .B).get (ordinalB 26)).middle=-1 := rfl
theorem knownB26order : ((boundedOriginalPalette 2 .B).get (ordinalB 26)).order=1 := rfl
theorem knownB27leading : ((boundedOriginalPalette 2 .B).get (ordinalB 27)).leading=3 := rfl
theorem knownB27middle : ((boundedOriginalPalette 2 .B).get (ordinalB 27)).middle=0 := rfl
theorem knownB27order : ((boundedOriginalPalette 2 .B).get (ordinalB 27)).order=2 := rfl
theorem knownB28leading : ((boundedOriginalPalette 2 .B).get (ordinalB 28)).leading=28 := rfl
theorem knownB28middle : ((boundedOriginalPalette 2 .B).get (ordinalB 28)).middle=-1 := rfl
theorem knownB28order : ((boundedOriginalPalette 2 .B).get (ordinalB 28)).order=2 := rfl
theorem knownB29leading : ((boundedOriginalPalette 2 .B).get (ordinalB 29)).leading=0 := rfl
theorem knownB29middle : ((boundedOriginalPalette 2 .B).get (ordinalB 29)).middle=-1 := rfl
theorem knownB29order : ((boundedOriginalPalette 2 .B).get (ordinalB 29)).order=3 := rfl
theorem knownB30leading : ((boundedOriginalPalette 2 .B).get (ordinalB 30)).leading=1 := rfl
theorem knownB30middle : ((boundedOriginalPalette 2 .B).get (ordinalB 30)).middle=0 := rfl
theorem knownB30order : ((boundedOriginalPalette 2 .B).get (ordinalB 30)).order=4 := rfl
theorem knownB31leading : ((boundedOriginalPalette 2 .B).get (ordinalB 31)).leading=24 := rfl
theorem knownB31middle : ((boundedOriginalPalette 2 .B).get (ordinalB 31)).middle=-1 := rfl
theorem knownB31order : ((boundedOriginalPalette 2 .B).get (ordinalB 31)).order=4 := rfl
theorem knownB32leading : ((boundedOriginalPalette 2 .B).get (ordinalB 32)).leading=0 := rfl
theorem knownB32middle : ((boundedOriginalPalette 2 .B).get (ordinalB 32)).middle=-1 := rfl
theorem knownB32order : ((boundedOriginalPalette 2 .B).get (ordinalB 32)).order=5 := rfl
theorem knownB33leading : ((boundedOriginalPalette 2 .B).get (ordinalB 33)).leading=1 := rfl
theorem knownB33middle : ((boundedOriginalPalette 2 .B).get (ordinalB 33)).middle=0 := rfl
theorem knownB33order : ((boundedOriginalPalette 2 .B).get (ordinalB 33)).order=6 := rfl
theorem knownB34leading : ((boundedOriginalPalette 2 .B).get (ordinalB 34)).leading=20 := rfl
theorem knownB34middle : ((boundedOriginalPalette 2 .B).get (ordinalB 34)).middle=-1 := rfl
theorem knownB34order : ((boundedOriginalPalette 2 .B).get (ordinalB 34)).order=6 := rfl
theorem knownB35leading : ((boundedOriginalPalette 2 .B).get (ordinalB 35)).leading=0 := rfl
theorem knownB35middle : ((boundedOriginalPalette 2 .B).get (ordinalB 35)).middle=-1 := rfl
theorem knownB35order : ((boundedOriginalPalette 2 .B).get (ordinalB 35)).order=7 := rfl
theorem knownB36leading : ((boundedOriginalPalette 2 .B).get (ordinalB 36)).leading=1 := rfl
theorem knownB36middle : ((boundedOriginalPalette 2 .B).get (ordinalB 36)).middle=0 := rfl
theorem knownB36order : ((boundedOriginalPalette 2 .B).get (ordinalB 36)).order=8 := rfl
theorem knownB37leading : ((boundedOriginalPalette 2 .B).get (ordinalB 37)).leading=16 := rfl
theorem knownB37middle : ((boundedOriginalPalette 2 .B).get (ordinalB 37)).middle=-1 := rfl
theorem knownB37order : ((boundedOriginalPalette 2 .B).get (ordinalB 37)).order=8 := rfl
private theorem finiteSum36 {M : Type*} [AddCommMonoid M] (f : Fin 36→M) :
    (∑ i,f i)=f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7+f 8+f 9+f 10+f 11+f 12+f 13+f 14+f 15+f 16+f 17+f 18+f 19+f 20+f 21+f 22+f 23+f 24+f 25+f 26+f 27+f 28+f 29+f 30+f 31+f 32+f 33+f 34+f 35 := by
  simp [Fin.sum_univ_succ,add_assoc]

private theorem finiteSum38 {M : Type*} [AddCommMonoid M] (f : Fin 38→M) :
    (∑ i,f i)=f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7+f 8+f 9+f 10+f 11+f 12+f 13+f 14+f 15+f 16+f 17+f 18+f 19+f 20+f 21+f 22+f 23+f 24+f 25+f 26+f 27+f 28+f 29+f 30+f 31+f 32+f 33+f 34+f 35+f 36+f 37 := by
  simp [Fin.sum_univ_succ,add_assoc]

private theorem finiteSum39 {M : Type*} [AddCommMonoid M] (f : Fin 39→M) :
    (∑ i,f i)=f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7+f 8+f 9+f 10+f 11+f 12+f 13+f 14+f 15+f 16+f 17+f 18+f 19+f 20+f 21+f 22+f 23+f 24+f 25+f 26+f 27+f 28+f 29+f 30+f 31+f 32+f 33+f 34+f 35+f 36+f 37+f 38 := by
  simp [Fin.sum_univ_succ,add_assoc]

private theorem finiteSum41 {M : Type*} [AddCommMonoid M] (f : Fin 41→M) :
    (∑ i,f i)=f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7+f 8+f 9+f 10+f 11+f 12+f 13+f 14+f 15+f 16+f 17+f 18+f 19+f 20+f 21+f 22+f 23+f 24+f 25+f 26+f 27+f 28+f 29+f 30+f 31+f 32+f 33+f 34+f 35+f 36+f 37+f 38+f 39+f 40 := by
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
theorem asNumeral36_1 : ((0:Fin 35).succ:Fin 36)=1 := rfl
theorem asNumeral36_2 : ((0:Fin 34).succ.succ:Fin 36)=2 := rfl
theorem asNumeral36_3 : ((0:Fin 33).succ.succ.succ:Fin 36)=3 := rfl
theorem asNumeral36_4 : ((0:Fin 32).succ.succ.succ.succ:Fin 36)=4 := rfl
theorem asNumeral36_5 : ((0:Fin 31).succ.succ.succ.succ.succ:Fin 36)=5 := rfl
theorem asNumeral36_6 : ((0:Fin 30).succ.succ.succ.succ.succ.succ:Fin 36)=6 := rfl
theorem asNumeral36_7 : ((0:Fin 29).succ.succ.succ.succ.succ.succ.succ:Fin 36)=7 := rfl
theorem asNumeral36_8 : ((0:Fin 28).succ.succ.succ.succ.succ.succ.succ.succ:Fin 36)=8 := rfl
theorem asNumeral36_9 : ((0:Fin 27).succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 36)=9 := rfl
theorem asNumeral36_10 : ((0:Fin 26).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 36)=10 := rfl
theorem asNumeral36_11 : ((0:Fin 25).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 36)=11 := rfl
theorem asNumeral36_12 : ((0:Fin 24).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 36)=12 := rfl
theorem asNumeral36_13 : ((0:Fin 23).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 36)=13 := rfl
theorem asNumeral36_14 : ((0:Fin 22).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 36)=14 := rfl
theorem asNumeral36_15 : ((0:Fin 21).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 36)=15 := rfl
theorem asNumeral36_16 : ((0:Fin 20).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 36)=16 := rfl
theorem asNumeral36_17 : ((0:Fin 19).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 36)=17 := rfl
theorem asNumeral36_18 : ((0:Fin 18).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 36)=18 := rfl
theorem asNumeral36_19 : ((0:Fin 17).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 36)=19 := rfl
theorem asNumeral36_20 : ((0:Fin 16).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 36)=20 := rfl
theorem asNumeral36_21 : ((0:Fin 15).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 36)=21 := rfl
theorem asNumeral36_22 : ((0:Fin 14).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 36)=22 := rfl
theorem asNumeral36_23 : ((0:Fin 13).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 36)=23 := rfl
theorem asNumeral36_24 : ((0:Fin 12).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 36)=24 := rfl
theorem asNumeral36_25 : ((0:Fin 11).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 36)=25 := rfl
theorem asNumeral36_26 : ((0:Fin 10).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 36)=26 := rfl
theorem asNumeral36_27 : ((0:Fin 9).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 36)=27 := rfl
theorem asNumeral36_28 : ((0:Fin 8).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 36)=28 := rfl
theorem asNumeral36_29 : ((0:Fin 7).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 36)=29 := rfl
theorem asNumeral36_30 : ((0:Fin 6).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 36)=30 := rfl
theorem asNumeral36_31 : ((0:Fin 5).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 36)=31 := rfl
theorem asNumeral36_32 : ((0:Fin 4).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 36)=32 := rfl
theorem asNumeral36_33 : ((0:Fin 3).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 36)=33 := rfl
theorem asNumeral36_34 : ((0:Fin 2).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 36)=34 := rfl
theorem asNumeral36_35 : ((0:Fin 1).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 36)=35 := rfl
theorem asNumeral38_1 : ((0:Fin 37).succ:Fin 38)=1 := rfl
theorem asNumeral38_2 : ((0:Fin 36).succ.succ:Fin 38)=2 := rfl
theorem asNumeral38_3 : ((0:Fin 35).succ.succ.succ:Fin 38)=3 := rfl
theorem asNumeral38_4 : ((0:Fin 34).succ.succ.succ.succ:Fin 38)=4 := rfl
theorem asNumeral38_5 : ((0:Fin 33).succ.succ.succ.succ.succ:Fin 38)=5 := rfl
theorem asNumeral38_6 : ((0:Fin 32).succ.succ.succ.succ.succ.succ:Fin 38)=6 := rfl
theorem asNumeral38_7 : ((0:Fin 31).succ.succ.succ.succ.succ.succ.succ:Fin 38)=7 := rfl
theorem asNumeral38_8 : ((0:Fin 30).succ.succ.succ.succ.succ.succ.succ.succ:Fin 38)=8 := rfl
theorem asNumeral38_9 : ((0:Fin 29).succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 38)=9 := rfl
theorem asNumeral38_10 : ((0:Fin 28).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 38)=10 := rfl
theorem asNumeral38_11 : ((0:Fin 27).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 38)=11 := rfl
theorem asNumeral38_12 : ((0:Fin 26).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 38)=12 := rfl
theorem asNumeral38_13 : ((0:Fin 25).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 38)=13 := rfl
theorem asNumeral38_14 : ((0:Fin 24).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 38)=14 := rfl
theorem asNumeral38_15 : ((0:Fin 23).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 38)=15 := rfl
theorem asNumeral38_16 : ((0:Fin 22).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 38)=16 := rfl
theorem asNumeral38_17 : ((0:Fin 21).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 38)=17 := rfl
theorem asNumeral38_18 : ((0:Fin 20).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 38)=18 := rfl
theorem asNumeral38_19 : ((0:Fin 19).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 38)=19 := rfl
theorem asNumeral38_20 : ((0:Fin 18).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 38)=20 := rfl
theorem asNumeral38_21 : ((0:Fin 17).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 38)=21 := rfl
theorem asNumeral38_22 : ((0:Fin 16).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 38)=22 := rfl
theorem asNumeral38_23 : ((0:Fin 15).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 38)=23 := rfl
theorem asNumeral38_24 : ((0:Fin 14).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 38)=24 := rfl
theorem asNumeral38_25 : ((0:Fin 13).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 38)=25 := rfl
theorem asNumeral38_26 : ((0:Fin 12).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 38)=26 := rfl
theorem asNumeral38_27 : ((0:Fin 11).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 38)=27 := rfl
theorem asNumeral38_28 : ((0:Fin 10).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 38)=28 := rfl
theorem asNumeral38_29 : ((0:Fin 9).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 38)=29 := rfl
theorem asNumeral38_30 : ((0:Fin 8).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 38)=30 := rfl
theorem asNumeral38_31 : ((0:Fin 7).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 38)=31 := rfl
theorem asNumeral38_32 : ((0:Fin 6).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 38)=32 := rfl
theorem asNumeral38_33 : ((0:Fin 5).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 38)=33 := rfl
theorem asNumeral38_34 : ((0:Fin 4).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 38)=34 := rfl
theorem asNumeral38_35 : ((0:Fin 3).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 38)=35 := rfl
theorem asNumeral38_36 : ((0:Fin 2).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 38)=36 := rfl
theorem asNumeral38_37 : ((0:Fin 1).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 38)=37 := rfl
theorem asNumeral39_1 : ((0:Fin 38).succ:Fin 39)=1 := rfl
theorem asNumeral39_2 : ((0:Fin 37).succ.succ:Fin 39)=2 := rfl
theorem asNumeral39_3 : ((0:Fin 36).succ.succ.succ:Fin 39)=3 := rfl
theorem asNumeral39_4 : ((0:Fin 35).succ.succ.succ.succ:Fin 39)=4 := rfl
theorem asNumeral39_5 : ((0:Fin 34).succ.succ.succ.succ.succ:Fin 39)=5 := rfl
theorem asNumeral39_6 : ((0:Fin 33).succ.succ.succ.succ.succ.succ:Fin 39)=6 := rfl
theorem asNumeral39_7 : ((0:Fin 32).succ.succ.succ.succ.succ.succ.succ:Fin 39)=7 := rfl
theorem asNumeral39_8 : ((0:Fin 31).succ.succ.succ.succ.succ.succ.succ.succ:Fin 39)=8 := rfl
theorem asNumeral39_9 : ((0:Fin 30).succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 39)=9 := rfl
theorem asNumeral39_10 : ((0:Fin 29).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 39)=10 := rfl
theorem asNumeral39_11 : ((0:Fin 28).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 39)=11 := rfl
theorem asNumeral39_12 : ((0:Fin 27).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 39)=12 := rfl
theorem asNumeral39_13 : ((0:Fin 26).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 39)=13 := rfl
theorem asNumeral39_14 : ((0:Fin 25).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 39)=14 := rfl
theorem asNumeral39_15 : ((0:Fin 24).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 39)=15 := rfl
theorem asNumeral39_16 : ((0:Fin 23).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 39)=16 := rfl
theorem asNumeral39_17 : ((0:Fin 22).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 39)=17 := rfl
theorem asNumeral39_18 : ((0:Fin 21).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 39)=18 := rfl
theorem asNumeral39_19 : ((0:Fin 20).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 39)=19 := rfl
theorem asNumeral39_20 : ((0:Fin 19).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 39)=20 := rfl
theorem asNumeral39_21 : ((0:Fin 18).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 39)=21 := rfl
theorem asNumeral39_22 : ((0:Fin 17).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 39)=22 := rfl
theorem asNumeral39_23 : ((0:Fin 16).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 39)=23 := rfl
theorem asNumeral39_24 : ((0:Fin 15).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 39)=24 := rfl
theorem asNumeral39_25 : ((0:Fin 14).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 39)=25 := rfl
theorem asNumeral39_26 : ((0:Fin 13).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 39)=26 := rfl
theorem asNumeral39_27 : ((0:Fin 12).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 39)=27 := rfl
theorem asNumeral39_28 : ((0:Fin 11).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 39)=28 := rfl
theorem asNumeral39_29 : ((0:Fin 10).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 39)=29 := rfl
theorem asNumeral39_30 : ((0:Fin 9).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 39)=30 := rfl
theorem asNumeral39_31 : ((0:Fin 8).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 39)=31 := rfl
theorem asNumeral39_32 : ((0:Fin 7).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 39)=32 := rfl
theorem asNumeral39_33 : ((0:Fin 6).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 39)=33 := rfl
theorem asNumeral39_34 : ((0:Fin 5).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 39)=34 := rfl
theorem asNumeral39_35 : ((0:Fin 4).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 39)=35 := rfl
theorem asNumeral39_36 : ((0:Fin 3).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 39)=36 := rfl
theorem asNumeral39_37 : ((0:Fin 2).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 39)=37 := rfl
theorem asNumeral39_38 : ((0:Fin 1).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 39)=38 := rfl
theorem asNumeral41_1 : ((0:Fin 40).succ:Fin 41)=1 := rfl
theorem asNumeral41_2 : ((0:Fin 39).succ.succ:Fin 41)=2 := rfl
theorem asNumeral41_3 : ((0:Fin 38).succ.succ.succ:Fin 41)=3 := rfl
theorem asNumeral41_4 : ((0:Fin 37).succ.succ.succ.succ:Fin 41)=4 := rfl
theorem asNumeral41_5 : ((0:Fin 36).succ.succ.succ.succ.succ:Fin 41)=5 := rfl
theorem asNumeral41_6 : ((0:Fin 35).succ.succ.succ.succ.succ.succ:Fin 41)=6 := rfl
theorem asNumeral41_7 : ((0:Fin 34).succ.succ.succ.succ.succ.succ.succ:Fin 41)=7 := rfl
theorem asNumeral41_8 : ((0:Fin 33).succ.succ.succ.succ.succ.succ.succ.succ:Fin 41)=8 := rfl
theorem asNumeral41_9 : ((0:Fin 32).succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 41)=9 := rfl
theorem asNumeral41_10 : ((0:Fin 31).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 41)=10 := rfl
theorem asNumeral41_11 : ((0:Fin 30).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 41)=11 := rfl
theorem asNumeral41_12 : ((0:Fin 29).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 41)=12 := rfl
theorem asNumeral41_13 : ((0:Fin 28).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 41)=13 := rfl
theorem asNumeral41_14 : ((0:Fin 27).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 41)=14 := rfl
theorem asNumeral41_15 : ((0:Fin 26).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 41)=15 := rfl
theorem asNumeral41_16 : ((0:Fin 25).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 41)=16 := rfl
theorem asNumeral41_17 : ((0:Fin 24).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 41)=17 := rfl
theorem asNumeral41_18 : ((0:Fin 23).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 41)=18 := rfl
theorem asNumeral41_19 : ((0:Fin 22).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 41)=19 := rfl
theorem asNumeral41_20 : ((0:Fin 21).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 41)=20 := rfl
theorem asNumeral41_21 : ((0:Fin 20).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 41)=21 := rfl
theorem asNumeral41_22 : ((0:Fin 19).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 41)=22 := rfl
theorem asNumeral41_23 : ((0:Fin 18).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 41)=23 := rfl
theorem asNumeral41_24 : ((0:Fin 17).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 41)=24 := rfl
theorem asNumeral41_25 : ((0:Fin 16).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 41)=25 := rfl
theorem asNumeral41_26 : ((0:Fin 15).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 41)=26 := rfl
theorem asNumeral41_27 : ((0:Fin 14).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 41)=27 := rfl
theorem asNumeral41_28 : ((0:Fin 13).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 41)=28 := rfl
theorem asNumeral41_29 : ((0:Fin 12).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 41)=29 := rfl
theorem asNumeral41_30 : ((0:Fin 11).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 41)=30 := rfl
theorem asNumeral41_31 : ((0:Fin 10).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 41)=31 := rfl
theorem asNumeral41_32 : ((0:Fin 9).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 41)=32 := rfl
theorem asNumeral41_33 : ((0:Fin 8).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 41)=33 := rfl
theorem asNumeral41_34 : ((0:Fin 7).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 41)=34 := rfl
theorem asNumeral41_35 : ((0:Fin 6).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 41)=35 := rfl
theorem asNumeral41_36 : ((0:Fin 5).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 41)=36 := rfl
theorem asNumeral41_37 : ((0:Fin 4).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 41)=37 := rfl
theorem asNumeral41_38 : ((0:Fin 3).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 41)=38 := rfl
theorem asNumeral41_39 : ((0:Fin 2).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 41)=39 := rfl
theorem asNumeral41_40 : ((0:Fin 1).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 41)=40 := rfl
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
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint2
