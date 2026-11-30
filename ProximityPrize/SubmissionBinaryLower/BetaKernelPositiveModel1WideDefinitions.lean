import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveModel1PackedLaws
import ProximityPrize.SubmissionBinaryLower.BetaKernelJ0Sums
import ProximityPrize.SubmissionBinaryLower.BetaKernelJ0PaletteValues
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint1
open BetaKernelPositiveModel1Rows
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

theorem sumOriginalKinds (P : PackedInput 1) (f : LevelOneRootColumn → ℤ) :
    (∑ k : Fin 3, ∑ i, f ((boundedOriginalPalette 1 (nodeKindOfIndex k)).get i) *
       P.nodeColumn (nodeKindOfIndex k) i) =
      (∑ i, f ((boundedOriginalPalette 1 .H).get i) * P.nodeColumn .H i) + (∑ i, f ((boundedOriginalPalette 1 .T).get i) * P.nodeColumn .T i) + (∑ i, f ((boundedOriginalPalette 1 .B).get i) * P.nodeColumn .B i) := by
  rw [Fin.sum_univ_three]
  rfl

def ordinalExt (i : Fin 29) : Fin (boundedExteriorPalette 1).length := ⟨i.val,by
  rw [show (boundedExteriorPalette 1).length=29 by decide +kernel]; exact i.isLt⟩
theorem sumOrdinalExt {M : Type*} [AddCommMonoid M] (f : Fin (boundedExteriorPalette 1).length → M) :
    (∑ i,f i)=(∑ i : Fin 29,f (ordinalExt i)) := by
  apply Fintype.sum_equiv (finCongr (show (boundedExteriorPalette 1).length=29 by decide +kernel))
  intro i; apply congrArg f; apply Fin.ext; rfl

theorem knownExt0leading : ((boundedExteriorPalette 1).get (ordinalExt 0)).leading=12 := rfl
theorem knownExt0middle : ((boundedExteriorPalette 1).get (ordinalExt 0)).middle=12 := rfl
theorem knownExt0order : ((boundedExteriorPalette 1).get (ordinalExt 0)).order=-3 := rfl
theorem knownExt1leading : ((boundedExteriorPalette 1).get (ordinalExt 1)).leading=13 := rfl
theorem knownExt1middle : ((boundedExteriorPalette 1).get (ordinalExt 1)).middle=11 := rfl
theorem knownExt1order : ((boundedExteriorPalette 1).get (ordinalExt 1)).order=-3 := rfl
theorem knownExt2leading : ((boundedExteriorPalette 1).get (ordinalExt 2)).leading=15 := rfl
theorem knownExt2middle : ((boundedExteriorPalette 1).get (ordinalExt 2)).middle=9 := rfl
theorem knownExt2order : ((boundedExteriorPalette 1).get (ordinalExt 2)).order=-3 := rfl
theorem knownExt3leading : ((boundedExteriorPalette 1).get (ordinalExt 3)).leading=17 := rfl
theorem knownExt3middle : ((boundedExteriorPalette 1).get (ordinalExt 3)).middle=7 := rfl
theorem knownExt3order : ((boundedExteriorPalette 1).get (ordinalExt 3)).order=-3 := rfl
theorem knownExt4leading : ((boundedExteriorPalette 1).get (ordinalExt 4)).leading=19 := rfl
theorem knownExt4middle : ((boundedExteriorPalette 1).get (ordinalExt 4)).middle=5 := rfl
theorem knownExt4order : ((boundedExteriorPalette 1).get (ordinalExt 4)).order=-3 := rfl
theorem knownExt5leading : ((boundedExteriorPalette 1).get (ordinalExt 5)).leading=21 := rfl
theorem knownExt5middle : ((boundedExteriorPalette 1).get (ordinalExt 5)).middle=3 := rfl
theorem knownExt5order : ((boundedExteriorPalette 1).get (ordinalExt 5)).order=-3 := rfl
theorem knownExt6leading : ((boundedExteriorPalette 1).get (ordinalExt 6)).leading=23 := rfl
theorem knownExt6middle : ((boundedExteriorPalette 1).get (ordinalExt 6)).middle=1 := rfl
theorem knownExt6order : ((boundedExteriorPalette 1).get (ordinalExt 6)).order=-3 := rfl
theorem knownExt7leading : ((boundedExteriorPalette 1).get (ordinalExt 7)).leading=24 := rfl
theorem knownExt7middle : ((boundedExteriorPalette 1).get (ordinalExt 7)).middle=0 := rfl
theorem knownExt7order : ((boundedExteriorPalette 1).get (ordinalExt 7)).order=-3 := rfl
theorem knownExt8leading : ((boundedExteriorPalette 1).get (ordinalExt 8)).leading=10 := rfl
theorem knownExt8middle : ((boundedExteriorPalette 1).get (ordinalExt 8)).middle=8 := rfl
theorem knownExt8order : ((boundedExteriorPalette 1).get (ordinalExt 8)).order=-2 := rfl
theorem knownExt9leading : ((boundedExteriorPalette 1).get (ordinalExt 9)).leading=12 := rfl
theorem knownExt9middle : ((boundedExteriorPalette 1).get (ordinalExt 9)).middle=6 := rfl
theorem knownExt9order : ((boundedExteriorPalette 1).get (ordinalExt 9)).order=-2 := rfl
theorem knownExt10leading : ((boundedExteriorPalette 1).get (ordinalExt 10)).leading=14 := rfl
theorem knownExt10middle : ((boundedExteriorPalette 1).get (ordinalExt 10)).middle=4 := rfl
theorem knownExt10order : ((boundedExteriorPalette 1).get (ordinalExt 10)).order=-2 := rfl
theorem knownExt11leading : ((boundedExteriorPalette 1).get (ordinalExt 11)).leading=16 := rfl
theorem knownExt11middle : ((boundedExteriorPalette 1).get (ordinalExt 11)).middle=2 := rfl
theorem knownExt11order : ((boundedExteriorPalette 1).get (ordinalExt 11)).order=-2 := rfl
theorem knownExt12leading : ((boundedExteriorPalette 1).get (ordinalExt 12)).leading=18 := rfl
theorem knownExt12middle : ((boundedExteriorPalette 1).get (ordinalExt 12)).middle=0 := rfl
theorem knownExt12order : ((boundedExteriorPalette 1).get (ordinalExt 12)).order=-2 := rfl
theorem knownExt13leading : ((boundedExteriorPalette 1).get (ordinalExt 13)).leading=7 := rfl
theorem knownExt13middle : ((boundedExteriorPalette 1).get (ordinalExt 13)).middle=7 := rfl
theorem knownExt13order : ((boundedExteriorPalette 1).get (ordinalExt 13)).order=-1 := rfl
theorem knownExt14leading : ((boundedExteriorPalette 1).get (ordinalExt 14)).leading=9 := rfl
theorem knownExt14middle : ((boundedExteriorPalette 1).get (ordinalExt 14)).middle=5 := rfl
theorem knownExt14order : ((boundedExteriorPalette 1).get (ordinalExt 14)).order=-1 := rfl
theorem knownExt15leading : ((boundedExteriorPalette 1).get (ordinalExt 15)).leading=11 := rfl
theorem knownExt15middle : ((boundedExteriorPalette 1).get (ordinalExt 15)).middle=3 := rfl
theorem knownExt15order : ((boundedExteriorPalette 1).get (ordinalExt 15)).order=-1 := rfl
theorem knownExt16leading : ((boundedExteriorPalette 1).get (ordinalExt 16)).leading=13 := rfl
theorem knownExt16middle : ((boundedExteriorPalette 1).get (ordinalExt 16)).middle=1 := rfl
theorem knownExt16order : ((boundedExteriorPalette 1).get (ordinalExt 16)).order=-1 := rfl
theorem knownExt17leading : ((boundedExteriorPalette 1).get (ordinalExt 17)).leading=18 := rfl
theorem knownExt17middle : ((boundedExteriorPalette 1).get (ordinalExt 17)).middle=0 := rfl
theorem knownExt17order : ((boundedExteriorPalette 1).get (ordinalExt 17)).order=-1 := rfl
theorem knownExt18leading : ((boundedExteriorPalette 1).get (ordinalExt 18)).leading=4 := rfl
theorem knownExt18middle : ((boundedExteriorPalette 1).get (ordinalExt 18)).middle=4 := rfl
theorem knownExt18order : ((boundedExteriorPalette 1).get (ordinalExt 18)).order=0 := rfl
theorem knownExt19leading : ((boundedExteriorPalette 1).get (ordinalExt 19)).leading=6 := rfl
theorem knownExt19middle : ((boundedExteriorPalette 1).get (ordinalExt 19)).middle=2 := rfl
theorem knownExt19order : ((boundedExteriorPalette 1).get (ordinalExt 19)).order=0 := rfl
theorem knownExt20leading : ((boundedExteriorPalette 1).get (ordinalExt 20)).leading=8 := rfl
theorem knownExt20middle : ((boundedExteriorPalette 1).get (ordinalExt 20)).middle=0 := rfl
theorem knownExt20order : ((boundedExteriorPalette 1).get (ordinalExt 20)).order=0 := rfl
theorem knownExt21leading : ((boundedExteriorPalette 1).get (ordinalExt 21)).leading=2 := rfl
theorem knownExt21middle : ((boundedExteriorPalette 1).get (ordinalExt 21)).middle=6 := rfl
theorem knownExt21order : ((boundedExteriorPalette 1).get (ordinalExt 21)).order=1 := rfl
theorem knownExt22leading : ((boundedExteriorPalette 1).get (ordinalExt 22)).leading=3 := rfl
theorem knownExt22middle : ((boundedExteriorPalette 1).get (ordinalExt 22)).middle=1 := rfl
theorem knownExt22order : ((boundedExteriorPalette 1).get (ordinalExt 22)).order=1 := rfl
theorem knownExt23leading : ((boundedExteriorPalette 1).get (ordinalExt 23)).leading=8 := rfl
theorem knownExt23middle : ((boundedExteriorPalette 1).get (ordinalExt 23)).middle=0 := rfl
theorem knownExt23order : ((boundedExteriorPalette 1).get (ordinalExt 23)).order=1 := rfl
theorem knownExt24leading : ((boundedExteriorPalette 1).get (ordinalExt 24)).leading=0 := rfl
theorem knownExt24middle : ((boundedExteriorPalette 1).get (ordinalExt 24)).middle=0 := rfl
theorem knownExt24order : ((boundedExteriorPalette 1).get (ordinalExt 24)).order=2 := rfl
theorem knownExt25leading : ((boundedExteriorPalette 1).get (ordinalExt 25)).leading=0 := rfl
theorem knownExt25middle : ((boundedExteriorPalette 1).get (ordinalExt 25)).middle=0 := rfl
theorem knownExt25order : ((boundedExteriorPalette 1).get (ordinalExt 25)).order=3 := rfl
theorem knownExt26leading : ((boundedExteriorPalette 1).get (ordinalExt 26)).leading=0 := rfl
theorem knownExt26middle : ((boundedExteriorPalette 1).get (ordinalExt 26)).middle=0 := rfl
theorem knownExt26order : ((boundedExteriorPalette 1).get (ordinalExt 26)).order=4 := rfl
theorem knownExt27leading : ((boundedExteriorPalette 1).get (ordinalExt 27)).leading=0 := rfl
theorem knownExt27middle : ((boundedExteriorPalette 1).get (ordinalExt 27)).middle=0 := rfl
theorem knownExt27order : ((boundedExteriorPalette 1).get (ordinalExt 27)).order=5 := rfl
theorem knownExt28leading : ((boundedExteriorPalette 1).get (ordinalExt 28)).leading=0 := rfl
theorem knownExt28middle : ((boundedExteriorPalette 1).get (ordinalExt 28)).middle=0 := rfl
theorem knownExt28order : ((boundedExteriorPalette 1).get (ordinalExt 28)).order=6 := rfl
def ordinalH (i : Fin 25) : Fin (boundedOriginalPalette 1 .H).length := ⟨i.val,by
  rw [show (boundedOriginalPalette 1 .H).length=25 by decide +kernel]; exact i.isLt⟩
theorem sumOrdinalH {M : Type*} [AddCommMonoid M] (f : Fin (boundedOriginalPalette 1 .H).length → M) :
    (∑ i,f i)=(∑ i : Fin 25,f (ordinalH i)) := by
  apply Fintype.sum_equiv (finCongr (show (boundedOriginalPalette 1 .H).length=25 by decide +kernel))
  intro i; apply congrArg f; apply Fin.ext; rfl

theorem sumOriginalAtH (P : PackedInput 1) :
    (∑ i, P.nodeColumn (nodeKindOfIndex (0 : Fin 3)) i) =
      (∑ i, P.nodeColumn .H i) := rfl

theorem knownH0leading : ((boundedOriginalPalette 1 .H).get (ordinalH 0)).leading=23 := rfl
theorem knownH0middle : ((boundedOriginalPalette 1 .H).get (ordinalH 0)).middle=0 := rfl
theorem knownH0order : ((boundedOriginalPalette 1 .H).get (ordinalH 0)).order=-3 := rfl
theorem knownH1leading : ((boundedOriginalPalette 1 .H).get (ordinalH 1)).leading=9 := rfl
theorem knownH1middle : ((boundedOriginalPalette 1 .H).get (ordinalH 1)).middle=10 := rfl
theorem knownH1order : ((boundedOriginalPalette 1 .H).get (ordinalH 1)).order=-2 := rfl
theorem knownH2leading : ((boundedOriginalPalette 1 .H).get (ordinalH 2)).leading=11 := rfl
theorem knownH2middle : ((boundedOriginalPalette 1 .H).get (ordinalH 2)).middle=8 := rfl
theorem knownH2order : ((boundedOriginalPalette 1 .H).get (ordinalH 2)).order=-2 := rfl
theorem knownH3leading : ((boundedOriginalPalette 1 .H).get (ordinalH 3)).leading=13 := rfl
theorem knownH3middle : ((boundedOriginalPalette 1 .H).get (ordinalH 3)).middle=6 := rfl
theorem knownH3order : ((boundedOriginalPalette 1 .H).get (ordinalH 3)).order=-2 := rfl
theorem knownH4leading : ((boundedOriginalPalette 1 .H).get (ordinalH 4)).leading=15 := rfl
theorem knownH4middle : ((boundedOriginalPalette 1 .H).get (ordinalH 4)).middle=4 := rfl
theorem knownH4order : ((boundedOriginalPalette 1 .H).get (ordinalH 4)).order=-2 := rfl
theorem knownH5leading : ((boundedOriginalPalette 1 .H).get (ordinalH 5)).leading=17 := rfl
theorem knownH5middle : ((boundedOriginalPalette 1 .H).get (ordinalH 5)).middle=2 := rfl
theorem knownH5order : ((boundedOriginalPalette 1 .H).get (ordinalH 5)).order=-2 := rfl
theorem knownH6leading : ((boundedOriginalPalette 1 .H).get (ordinalH 6)).leading=19 := rfl
theorem knownH6middle : ((boundedOriginalPalette 1 .H).get (ordinalH 6)).middle=0 := rfl
theorem knownH6order : ((boundedOriginalPalette 1 .H).get (ordinalH 6)).order=-2 := rfl
theorem knownH7leading : ((boundedOriginalPalette 1 .H).get (ordinalH 7)).leading=8 := rfl
theorem knownH7middle : ((boundedOriginalPalette 1 .H).get (ordinalH 7)).middle=7 := rfl
theorem knownH7order : ((boundedOriginalPalette 1 .H).get (ordinalH 7)).order=-1 := rfl
theorem knownH8leading : ((boundedOriginalPalette 1 .H).get (ordinalH 8)).leading=10 := rfl
theorem knownH8middle : ((boundedOriginalPalette 1 .H).get (ordinalH 8)).middle=5 := rfl
theorem knownH8order : ((boundedOriginalPalette 1 .H).get (ordinalH 8)).order=-1 := rfl
theorem knownH9leading : ((boundedOriginalPalette 1 .H).get (ordinalH 9)).leading=12 := rfl
theorem knownH9middle : ((boundedOriginalPalette 1 .H).get (ordinalH 9)).middle=3 := rfl
theorem knownH9order : ((boundedOriginalPalette 1 .H).get (ordinalH 9)).order=-1 := rfl
theorem knownH10leading : ((boundedOriginalPalette 1 .H).get (ordinalH 10)).leading=14 := rfl
theorem knownH10middle : ((boundedOriginalPalette 1 .H).get (ordinalH 10)).middle=1 := rfl
theorem knownH10order : ((boundedOriginalPalette 1 .H).get (ordinalH 10)).order=-1 := rfl
theorem knownH11leading : ((boundedOriginalPalette 1 .H).get (ordinalH 11)).leading=19 := rfl
theorem knownH11middle : ((boundedOriginalPalette 1 .H).get (ordinalH 11)).middle=0 := rfl
theorem knownH11order : ((boundedOriginalPalette 1 .H).get (ordinalH 11)).order=-1 := rfl
theorem knownH12leading : ((boundedOriginalPalette 1 .H).get (ordinalH 12)).leading=5 := rfl
theorem knownH12middle : ((boundedOriginalPalette 1 .H).get (ordinalH 12)).middle=4 := rfl
theorem knownH12order : ((boundedOriginalPalette 1 .H).get (ordinalH 12)).order=0 := rfl
theorem knownH13leading : ((boundedOriginalPalette 1 .H).get (ordinalH 13)).leading=7 := rfl
theorem knownH13middle : ((boundedOriginalPalette 1 .H).get (ordinalH 13)).middle=2 := rfl
theorem knownH13order : ((boundedOriginalPalette 1 .H).get (ordinalH 13)).order=0 := rfl
theorem knownH14leading : ((boundedOriginalPalette 1 .H).get (ordinalH 14)).leading=9 := rfl
theorem knownH14middle : ((boundedOriginalPalette 1 .H).get (ordinalH 14)).middle=0 := rfl
theorem knownH14order : ((boundedOriginalPalette 1 .H).get (ordinalH 14)).order=0 := rfl
theorem knownH15leading : ((boundedOriginalPalette 1 .H).get (ordinalH 15)).leading=2 := rfl
theorem knownH15middle : ((boundedOriginalPalette 1 .H).get (ordinalH 15)).middle=3 := rfl
theorem knownH15order : ((boundedOriginalPalette 1 .H).get (ordinalH 15)).order=1 := rfl
theorem knownH16leading : ((boundedOriginalPalette 1 .H).get (ordinalH 16)).leading=4 := rfl
theorem knownH16middle : ((boundedOriginalPalette 1 .H).get (ordinalH 16)).middle=1 := rfl
theorem knownH16order : ((boundedOriginalPalette 1 .H).get (ordinalH 16)).order=1 := rfl
theorem knownH17leading : ((boundedOriginalPalette 1 .H).get (ordinalH 17)).leading=15 := rfl
theorem knownH17middle : ((boundedOriginalPalette 1 .H).get (ordinalH 17)).middle=0 := rfl
theorem knownH17order : ((boundedOriginalPalette 1 .H).get (ordinalH 17)).order=1 := rfl
theorem knownH18leading : ((boundedOriginalPalette 1 .H).get (ordinalH 18)).leading=1 := rfl
theorem knownH18middle : ((boundedOriginalPalette 1 .H).get (ordinalH 18)).middle=0 := rfl
theorem knownH18order : ((boundedOriginalPalette 1 .H).get (ordinalH 18)).order=2 := rfl
theorem knownH19leading : ((boundedOriginalPalette 1 .H).get (ordinalH 19)).leading=0 := rfl
theorem knownH19middle : ((boundedOriginalPalette 1 .H).get (ordinalH 19)).middle=1 := rfl
theorem knownH19order : ((boundedOriginalPalette 1 .H).get (ordinalH 19)).order=3 := rfl
theorem knownH20leading : ((boundedOriginalPalette 1 .H).get (ordinalH 20)).leading=11 := rfl
theorem knownH20middle : ((boundedOriginalPalette 1 .H).get (ordinalH 20)).middle=0 := rfl
theorem knownH20order : ((boundedOriginalPalette 1 .H).get (ordinalH 20)).order=3 := rfl
theorem knownH21leading : ((boundedOriginalPalette 1 .H).get (ordinalH 21)).leading=1 := rfl
theorem knownH21middle : ((boundedOriginalPalette 1 .H).get (ordinalH 21)).middle=0 := rfl
theorem knownH21order : ((boundedOriginalPalette 1 .H).get (ordinalH 21)).order=4 := rfl
theorem knownH22leading : ((boundedOriginalPalette 1 .H).get (ordinalH 22)).leading=0 := rfl
theorem knownH22middle : ((boundedOriginalPalette 1 .H).get (ordinalH 22)).middle=1 := rfl
theorem knownH22order : ((boundedOriginalPalette 1 .H).get (ordinalH 22)).order=5 := rfl
theorem knownH23leading : ((boundedOriginalPalette 1 .H).get (ordinalH 23)).leading=7 := rfl
theorem knownH23middle : ((boundedOriginalPalette 1 .H).get (ordinalH 23)).middle=0 := rfl
theorem knownH23order : ((boundedOriginalPalette 1 .H).get (ordinalH 23)).order=5 := rfl
theorem knownH24leading : ((boundedOriginalPalette 1 .H).get (ordinalH 24)).leading=1 := rfl
theorem knownH24middle : ((boundedOriginalPalette 1 .H).get (ordinalH 24)).middle=0 := rfl
theorem knownH24order : ((boundedOriginalPalette 1 .H).get (ordinalH 24)).order=6 := rfl
def ordinalT (i : Fin 30) : Fin (boundedOriginalPalette 1 .T).length := ⟨i.val,by
  rw [show (boundedOriginalPalette 1 .T).length=30 by decide +kernel]; exact i.isLt⟩
theorem sumOrdinalT {M : Type*} [AddCommMonoid M] (f : Fin (boundedOriginalPalette 1 .T).length → M) :
    (∑ i,f i)=(∑ i : Fin 30,f (ordinalT i)) := by
  apply Fintype.sum_equiv (finCongr (show (boundedOriginalPalette 1 .T).length=30 by decide +kernel))
  intro i; apply congrArg f; apply Fin.ext; rfl

theorem sumOriginalAtT (P : PackedInput 1) :
    (∑ i, P.nodeColumn (nodeKindOfIndex (1 : Fin 3)) i) =
      (∑ i, P.nodeColumn .T i) := rfl

theorem knownT0leading : ((boundedOriginalPalette 1 .T).get (ordinalT 0)).leading=24 := rfl
theorem knownT0middle : ((boundedOriginalPalette 1 .T).get (ordinalT 0)).middle=-1 := rfl
theorem knownT0order : ((boundedOriginalPalette 1 .T).get (ordinalT 0)).order=-4 := rfl
theorem knownT1leading : ((boundedOriginalPalette 1 .T).get (ordinalT 1)).leading=11 := rfl
theorem knownT1middle : ((boundedOriginalPalette 1 .T).get (ordinalT 1)).middle=10 := rfl
theorem knownT1order : ((boundedOriginalPalette 1 .T).get (ordinalT 1)).order=-3 := rfl
theorem knownT2leading : ((boundedOriginalPalette 1 .T).get (ordinalT 2)).leading=12 := rfl
theorem knownT2middle : ((boundedOriginalPalette 1 .T).get (ordinalT 2)).middle=9 := rfl
theorem knownT2order : ((boundedOriginalPalette 1 .T).get (ordinalT 2)).order=-3 := rfl
theorem knownT3leading : ((boundedOriginalPalette 1 .T).get (ordinalT 3)).leading=14 := rfl
theorem knownT3middle : ((boundedOriginalPalette 1 .T).get (ordinalT 3)).middle=7 := rfl
theorem knownT3order : ((boundedOriginalPalette 1 .T).get (ordinalT 3)).order=-3 := rfl
theorem knownT4leading : ((boundedOriginalPalette 1 .T).get (ordinalT 4)).leading=16 := rfl
theorem knownT4middle : ((boundedOriginalPalette 1 .T).get (ordinalT 4)).middle=5 := rfl
theorem knownT4order : ((boundedOriginalPalette 1 .T).get (ordinalT 4)).order=-3 := rfl
theorem knownT5leading : ((boundedOriginalPalette 1 .T).get (ordinalT 5)).leading=18 := rfl
theorem knownT5middle : ((boundedOriginalPalette 1 .T).get (ordinalT 5)).middle=3 := rfl
theorem knownT5order : ((boundedOriginalPalette 1 .T).get (ordinalT 5)).order=-3 := rfl
theorem knownT6leading : ((boundedOriginalPalette 1 .T).get (ordinalT 6)).leading=20 := rfl
theorem knownT6middle : ((boundedOriginalPalette 1 .T).get (ordinalT 6)).middle=1 := rfl
theorem knownT6order : ((boundedOriginalPalette 1 .T).get (ordinalT 6)).order=-3 := rfl
theorem knownT7leading : ((boundedOriginalPalette 1 .T).get (ordinalT 7)).leading=23 := rfl
theorem knownT7middle : ((boundedOriginalPalette 1 .T).get (ordinalT 7)).middle=0 := rfl
theorem knownT7order : ((boundedOriginalPalette 1 .T).get (ordinalT 7)).order=-3 := rfl
theorem knownT8leading : ((boundedOriginalPalette 1 .T).get (ordinalT 8)).leading=24 := rfl
theorem knownT8middle : ((boundedOriginalPalette 1 .T).get (ordinalT 8)).middle=-1 := rfl
theorem knownT8order : ((boundedOriginalPalette 1 .T).get (ordinalT 8)).order=-3 := rfl
theorem knownT9leading : ((boundedOriginalPalette 1 .T).get (ordinalT 9)).leading=9 := rfl
theorem knownT9middle : ((boundedOriginalPalette 1 .T).get (ordinalT 9)).middle=6 := rfl
theorem knownT9order : ((boundedOriginalPalette 1 .T).get (ordinalT 9)).order=-2 := rfl
theorem knownT10leading : ((boundedOriginalPalette 1 .T).get (ordinalT 10)).leading=11 := rfl
theorem knownT10middle : ((boundedOriginalPalette 1 .T).get (ordinalT 10)).middle=4 := rfl
theorem knownT10order : ((boundedOriginalPalette 1 .T).get (ordinalT 10)).order=-2 := rfl
theorem knownT11leading : ((boundedOriginalPalette 1 .T).get (ordinalT 11)).leading=13 := rfl
theorem knownT11middle : ((boundedOriginalPalette 1 .T).get (ordinalT 11)).middle=2 := rfl
theorem knownT11order : ((boundedOriginalPalette 1 .T).get (ordinalT 11)).order=-2 := rfl
theorem knownT12leading : ((boundedOriginalPalette 1 .T).get (ordinalT 12)).leading=15 := rfl
theorem knownT12middle : ((boundedOriginalPalette 1 .T).get (ordinalT 12)).middle=0 := rfl
theorem knownT12order : ((boundedOriginalPalette 1 .T).get (ordinalT 12)).order=-2 := rfl
theorem knownT13leading : ((boundedOriginalPalette 1 .T).get (ordinalT 13)).leading=20 := rfl
theorem knownT13middle : ((boundedOriginalPalette 1 .T).get (ordinalT 13)).middle=-1 := rfl
theorem knownT13order : ((boundedOriginalPalette 1 .T).get (ordinalT 13)).order=-2 := rfl
theorem knownT14leading : ((boundedOriginalPalette 1 .T).get (ordinalT 14)).leading=6 := rfl
theorem knownT14middle : ((boundedOriginalPalette 1 .T).get (ordinalT 14)).middle=5 := rfl
theorem knownT14order : ((boundedOriginalPalette 1 .T).get (ordinalT 14)).order=-1 := rfl
theorem knownT15leading : ((boundedOriginalPalette 1 .T).get (ordinalT 15)).leading=8 := rfl
theorem knownT15middle : ((boundedOriginalPalette 1 .T).get (ordinalT 15)).middle=3 := rfl
theorem knownT15order : ((boundedOriginalPalette 1 .T).get (ordinalT 15)).order=-1 := rfl
theorem knownT16leading : ((boundedOriginalPalette 1 .T).get (ordinalT 16)).leading=10 := rfl
theorem knownT16middle : ((boundedOriginalPalette 1 .T).get (ordinalT 16)).middle=1 := rfl
theorem knownT16order : ((boundedOriginalPalette 1 .T).get (ordinalT 16)).order=-1 := rfl
theorem knownT17leading : ((boundedOriginalPalette 1 .T).get (ordinalT 17)).leading=12 := rfl
theorem knownT17middle : ((boundedOriginalPalette 1 .T).get (ordinalT 17)).middle=-1 := rfl
theorem knownT17order : ((boundedOriginalPalette 1 .T).get (ordinalT 17)).order=-1 := rfl
theorem knownT18leading : ((boundedOriginalPalette 1 .T).get (ordinalT 18)).leading=3 := rfl
theorem knownT18middle : ((boundedOriginalPalette 1 .T).get (ordinalT 18)).middle=2 := rfl
theorem knownT18order : ((boundedOriginalPalette 1 .T).get (ordinalT 18)).order=0 := rfl
theorem knownT19leading : ((boundedOriginalPalette 1 .T).get (ordinalT 19)).leading=5 := rfl
theorem knownT19middle : ((boundedOriginalPalette 1 .T).get (ordinalT 19)).middle=0 := rfl
theorem knownT19order : ((boundedOriginalPalette 1 .T).get (ordinalT 19)).order=0 := rfl
theorem knownT20leading : ((boundedOriginalPalette 1 .T).get (ordinalT 20)).leading=16 := rfl
theorem knownT20middle : ((boundedOriginalPalette 1 .T).get (ordinalT 20)).middle=-1 := rfl
theorem knownT20order : ((boundedOriginalPalette 1 .T).get (ordinalT 20)).order=0 := rfl
theorem knownT21leading : ((boundedOriginalPalette 1 .T).get (ordinalT 21)).leading=2 := rfl
theorem knownT21middle : ((boundedOriginalPalette 1 .T).get (ordinalT 21)).middle=-1 := rfl
theorem knownT21order : ((boundedOriginalPalette 1 .T).get (ordinalT 21)).order=1 := rfl
theorem knownT22leading : ((boundedOriginalPalette 1 .T).get (ordinalT 22)).leading=1 := rfl
theorem knownT22middle : ((boundedOriginalPalette 1 .T).get (ordinalT 22)).middle=0 := rfl
theorem knownT22order : ((boundedOriginalPalette 1 .T).get (ordinalT 22)).order=2 := rfl
theorem knownT23leading : ((boundedOriginalPalette 1 .T).get (ordinalT 23)).leading=12 := rfl
theorem knownT23middle : ((boundedOriginalPalette 1 .T).get (ordinalT 23)).middle=-1 := rfl
theorem knownT23order : ((boundedOriginalPalette 1 .T).get (ordinalT 23)).order=2 := rfl
theorem knownT24leading : ((boundedOriginalPalette 1 .T).get (ordinalT 24)).leading=0 := rfl
theorem knownT24middle : ((boundedOriginalPalette 1 .T).get (ordinalT 24)).middle=-1 := rfl
theorem knownT24order : ((boundedOriginalPalette 1 .T).get (ordinalT 24)).order=3 := rfl
theorem knownT25leading : ((boundedOriginalPalette 1 .T).get (ordinalT 25)).leading=1 := rfl
theorem knownT25middle : ((boundedOriginalPalette 1 .T).get (ordinalT 25)).middle=0 := rfl
theorem knownT25order : ((boundedOriginalPalette 1 .T).get (ordinalT 25)).order=4 := rfl
theorem knownT26leading : ((boundedOriginalPalette 1 .T).get (ordinalT 26)).leading=8 := rfl
theorem knownT26middle : ((boundedOriginalPalette 1 .T).get (ordinalT 26)).middle=-1 := rfl
theorem knownT26order : ((boundedOriginalPalette 1 .T).get (ordinalT 26)).order=4 := rfl
theorem knownT27leading : ((boundedOriginalPalette 1 .T).get (ordinalT 27)).leading=0 := rfl
theorem knownT27middle : ((boundedOriginalPalette 1 .T).get (ordinalT 27)).middle=-1 := rfl
theorem knownT27order : ((boundedOriginalPalette 1 .T).get (ordinalT 27)).order=5 := rfl
theorem knownT28leading : ((boundedOriginalPalette 1 .T).get (ordinalT 28)).leading=1 := rfl
theorem knownT28middle : ((boundedOriginalPalette 1 .T).get (ordinalT 28)).middle=0 := rfl
theorem knownT28order : ((boundedOriginalPalette 1 .T).get (ordinalT 28)).order=6 := rfl
theorem knownT29leading : ((boundedOriginalPalette 1 .T).get (ordinalT 29)).leading=4 := rfl
theorem knownT29middle : ((boundedOriginalPalette 1 .T).get (ordinalT 29)).middle=-1 := rfl
theorem knownT29order : ((boundedOriginalPalette 1 .T).get (ordinalT 29)).order=6 := rfl
def ordinalB (i : Fin 27) : Fin (boundedOriginalPalette 1 .B).length := ⟨i.val,by
  rw [show (boundedOriginalPalette 1 .B).length=27 by decide +kernel]; exact i.isLt⟩
theorem sumOrdinalB {M : Type*} [AddCommMonoid M] (f : Fin (boundedOriginalPalette 1 .B).length → M) :
    (∑ i,f i)=(∑ i : Fin 27,f (ordinalB i)) := by
  apply Fintype.sum_equiv (finCongr (show (boundedOriginalPalette 1 .B).length=27 by decide +kernel))
  intro i; apply congrArg f; apply Fin.ext; rfl

theorem sumOriginalAtB (P : PackedInput 1) :
    (∑ i, P.nodeColumn (nodeKindOfIndex (2 : Fin 3)) i) =
      (∑ i, P.nodeColumn .B i) := rfl

theorem knownB0leading : ((boundedOriginalPalette 1 .B).get (ordinalB 0)).leading=24 := rfl
theorem knownB0middle : ((boundedOriginalPalette 1 .B).get (ordinalB 0)).middle=-1 := rfl
theorem knownB0order : ((boundedOriginalPalette 1 .B).get (ordinalB 0)).order=-4 := rfl
theorem knownB1leading : ((boundedOriginalPalette 1 .B).get (ordinalB 1)).leading=10 := rfl
theorem knownB1middle : ((boundedOriginalPalette 1 .B).get (ordinalB 1)).middle=9 := rfl
theorem knownB1order : ((boundedOriginalPalette 1 .B).get (ordinalB 1)).order=-3 := rfl
theorem knownB2leading : ((boundedOriginalPalette 1 .B).get (ordinalB 2)).leading=12 := rfl
theorem knownB2middle : ((boundedOriginalPalette 1 .B).get (ordinalB 2)).middle=7 := rfl
theorem knownB2order : ((boundedOriginalPalette 1 .B).get (ordinalB 2)).order=-3 := rfl
theorem knownB3leading : ((boundedOriginalPalette 1 .B).get (ordinalB 3)).leading=14 := rfl
theorem knownB3middle : ((boundedOriginalPalette 1 .B).get (ordinalB 3)).middle=5 := rfl
theorem knownB3order : ((boundedOriginalPalette 1 .B).get (ordinalB 3)).order=-3 := rfl
theorem knownB4leading : ((boundedOriginalPalette 1 .B).get (ordinalB 4)).leading=16 := rfl
theorem knownB4middle : ((boundedOriginalPalette 1 .B).get (ordinalB 4)).middle=3 := rfl
theorem knownB4order : ((boundedOriginalPalette 1 .B).get (ordinalB 4)).order=-3 := rfl
theorem knownB5leading : ((boundedOriginalPalette 1 .B).get (ordinalB 5)).leading=18 := rfl
theorem knownB5middle : ((boundedOriginalPalette 1 .B).get (ordinalB 5)).middle=1 := rfl
theorem knownB5order : ((boundedOriginalPalette 1 .B).get (ordinalB 5)).order=-3 := rfl
theorem knownB6leading : ((boundedOriginalPalette 1 .B).get (ordinalB 6)).leading=20 := rfl
theorem knownB6middle : ((boundedOriginalPalette 1 .B).get (ordinalB 6)).middle=-1 := rfl
theorem knownB6order : ((boundedOriginalPalette 1 .B).get (ordinalB 6)).order=-3 := rfl
theorem knownB7leading : ((boundedOriginalPalette 1 .B).get (ordinalB 7)).leading=9 := rfl
theorem knownB7middle : ((boundedOriginalPalette 1 .B).get (ordinalB 7)).middle=6 := rfl
theorem knownB7order : ((boundedOriginalPalette 1 .B).get (ordinalB 7)).order=-2 := rfl
theorem knownB8leading : ((boundedOriginalPalette 1 .B).get (ordinalB 8)).leading=11 := rfl
theorem knownB8middle : ((boundedOriginalPalette 1 .B).get (ordinalB 8)).middle=4 := rfl
theorem knownB8order : ((boundedOriginalPalette 1 .B).get (ordinalB 8)).order=-2 := rfl
theorem knownB9leading : ((boundedOriginalPalette 1 .B).get (ordinalB 9)).leading=13 := rfl
theorem knownB9middle : ((boundedOriginalPalette 1 .B).get (ordinalB 9)).middle=2 := rfl
theorem knownB9order : ((boundedOriginalPalette 1 .B).get (ordinalB 9)).order=-2 := rfl
theorem knownB10leading : ((boundedOriginalPalette 1 .B).get (ordinalB 10)).leading=15 := rfl
theorem knownB10middle : ((boundedOriginalPalette 1 .B).get (ordinalB 10)).middle=0 := rfl
theorem knownB10order : ((boundedOriginalPalette 1 .B).get (ordinalB 10)).order=-2 := rfl
theorem knownB11leading : ((boundedOriginalPalette 1 .B).get (ordinalB 11)).leading=20 := rfl
theorem knownB11middle : ((boundedOriginalPalette 1 .B).get (ordinalB 11)).middle=-1 := rfl
theorem knownB11order : ((boundedOriginalPalette 1 .B).get (ordinalB 11)).order=-2 := rfl
theorem knownB12leading : ((boundedOriginalPalette 1 .B).get (ordinalB 12)).leading=6 := rfl
theorem knownB12middle : ((boundedOriginalPalette 1 .B).get (ordinalB 12)).middle=3 := rfl
theorem knownB12order : ((boundedOriginalPalette 1 .B).get (ordinalB 12)).order=-1 := rfl
theorem knownB13leading : ((boundedOriginalPalette 1 .B).get (ordinalB 13)).leading=8 := rfl
theorem knownB13middle : ((boundedOriginalPalette 1 .B).get (ordinalB 13)).middle=1 := rfl
theorem knownB13order : ((boundedOriginalPalette 1 .B).get (ordinalB 13)).order=-1 := rfl
theorem knownB14leading : ((boundedOriginalPalette 1 .B).get (ordinalB 14)).leading=10 := rfl
theorem knownB14middle : ((boundedOriginalPalette 1 .B).get (ordinalB 14)).middle=-1 := rfl
theorem knownB14order : ((boundedOriginalPalette 1 .B).get (ordinalB 14)).order=-1 := rfl
theorem knownB15leading : ((boundedOriginalPalette 1 .B).get (ordinalB 15)).leading=3 := rfl
theorem knownB15middle : ((boundedOriginalPalette 1 .B).get (ordinalB 15)).middle=2 := rfl
theorem knownB15order : ((boundedOriginalPalette 1 .B).get (ordinalB 15)).order=0 := rfl
theorem knownB16leading : ((boundedOriginalPalette 1 .B).get (ordinalB 16)).leading=5 := rfl
theorem knownB16middle : ((boundedOriginalPalette 1 .B).get (ordinalB 16)).middle=0 := rfl
theorem knownB16order : ((boundedOriginalPalette 1 .B).get (ordinalB 16)).order=0 := rfl
theorem knownB17leading : ((boundedOriginalPalette 1 .B).get (ordinalB 17)).leading=16 := rfl
theorem knownB17middle : ((boundedOriginalPalette 1 .B).get (ordinalB 17)).middle=-1 := rfl
theorem knownB17order : ((boundedOriginalPalette 1 .B).get (ordinalB 17)).order=0 := rfl
theorem knownB18leading : ((boundedOriginalPalette 1 .B).get (ordinalB 18)).leading=0 := rfl
theorem knownB18middle : ((boundedOriginalPalette 1 .B).get (ordinalB 18)).middle=-1 := rfl
theorem knownB18order : ((boundedOriginalPalette 1 .B).get (ordinalB 18)).order=1 := rfl
theorem knownB19leading : ((boundedOriginalPalette 1 .B).get (ordinalB 19)).leading=1 := rfl
theorem knownB19middle : ((boundedOriginalPalette 1 .B).get (ordinalB 19)).middle=0 := rfl
theorem knownB19order : ((boundedOriginalPalette 1 .B).get (ordinalB 19)).order=2 := rfl
theorem knownB20leading : ((boundedOriginalPalette 1 .B).get (ordinalB 20)).leading=12 := rfl
theorem knownB20middle : ((boundedOriginalPalette 1 .B).get (ordinalB 20)).middle=-1 := rfl
theorem knownB20order : ((boundedOriginalPalette 1 .B).get (ordinalB 20)).order=2 := rfl
theorem knownB21leading : ((boundedOriginalPalette 1 .B).get (ordinalB 21)).leading=0 := rfl
theorem knownB21middle : ((boundedOriginalPalette 1 .B).get (ordinalB 21)).middle=-1 := rfl
theorem knownB21order : ((boundedOriginalPalette 1 .B).get (ordinalB 21)).order=3 := rfl
theorem knownB22leading : ((boundedOriginalPalette 1 .B).get (ordinalB 22)).leading=1 := rfl
theorem knownB22middle : ((boundedOriginalPalette 1 .B).get (ordinalB 22)).middle=0 := rfl
theorem knownB22order : ((boundedOriginalPalette 1 .B).get (ordinalB 22)).order=4 := rfl
theorem knownB23leading : ((boundedOriginalPalette 1 .B).get (ordinalB 23)).leading=8 := rfl
theorem knownB23middle : ((boundedOriginalPalette 1 .B).get (ordinalB 23)).middle=-1 := rfl
theorem knownB23order : ((boundedOriginalPalette 1 .B).get (ordinalB 23)).order=4 := rfl
theorem knownB24leading : ((boundedOriginalPalette 1 .B).get (ordinalB 24)).leading=0 := rfl
theorem knownB24middle : ((boundedOriginalPalette 1 .B).get (ordinalB 24)).middle=-1 := rfl
theorem knownB24order : ((boundedOriginalPalette 1 .B).get (ordinalB 24)).order=5 := rfl
theorem knownB25leading : ((boundedOriginalPalette 1 .B).get (ordinalB 25)).leading=1 := rfl
theorem knownB25middle : ((boundedOriginalPalette 1 .B).get (ordinalB 25)).middle=0 := rfl
theorem knownB25order : ((boundedOriginalPalette 1 .B).get (ordinalB 25)).order=6 := rfl
theorem knownB26leading : ((boundedOriginalPalette 1 .B).get (ordinalB 26)).leading=4 := rfl
theorem knownB26middle : ((boundedOriginalPalette 1 .B).get (ordinalB 26)).middle=-1 := rfl
theorem knownB26order : ((boundedOriginalPalette 1 .B).get (ordinalB 26)).order=6 := rfl
private theorem finiteSum25 {M : Type*} [AddCommMonoid M] (f : Fin 25→M) :
    (∑ i,f i)=f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7+f 8+f 9+f 10+f 11+f 12+f 13+f 14+f 15+f 16+f 17+f 18+f 19+f 20+f 21+f 22+f 23+f 24 := by
  simp [Fin.sum_univ_succ,add_assoc]

private theorem finiteSum27 {M : Type*} [AddCommMonoid M] (f : Fin 27→M) :
    (∑ i,f i)=f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7+f 8+f 9+f 10+f 11+f 12+f 13+f 14+f 15+f 16+f 17+f 18+f 19+f 20+f 21+f 22+f 23+f 24+f 25+f 26 := by
  simp [Fin.sum_univ_succ,add_assoc]

private theorem finiteSum29 {M : Type*} [AddCommMonoid M] (f : Fin 29→M) :
    (∑ i,f i)=f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7+f 8+f 9+f 10+f 11+f 12+f 13+f 14+f 15+f 16+f 17+f 18+f 19+f 20+f 21+f 22+f 23+f 24+f 25+f 26+f 27+f 28 := by
  simp [Fin.sum_univ_succ,add_assoc]

private theorem finiteSum30 {M : Type*} [AddCommMonoid M] (f : Fin 30→M) :
    (∑ i,f i)=f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7+f 8+f 9+f 10+f 11+f 12+f 13+f 14+f 15+f 16+f 17+f 18+f 19+f 20+f 21+f 22+f 23+f 24+f 25+f 26+f 27+f 28+f 29 := by
  simp [Fin.sum_univ_succ,add_assoc]

theorem asNumeral3_1 : ((0:Fin 2).succ:Fin 3)=1 := rfl
theorem asNumeral3_2 : ((0:Fin 1).succ.succ:Fin 3)=2 := rfl
theorem asNumeral7_1 : ((0:Fin 6).succ:Fin 7)=1 := rfl
theorem asNumeral7_2 : ((0:Fin 5).succ.succ:Fin 7)=2 := rfl
theorem asNumeral7_3 : ((0:Fin 4).succ.succ.succ:Fin 7)=3 := rfl
theorem asNumeral7_4 : ((0:Fin 3).succ.succ.succ.succ:Fin 7)=4 := rfl
theorem asNumeral7_5 : ((0:Fin 2).succ.succ.succ.succ.succ:Fin 7)=5 := rfl
theorem asNumeral7_6 : ((0:Fin 1).succ.succ.succ.succ.succ.succ:Fin 7)=6 := rfl
theorem asNumeral25_1 : ((0:Fin 24).succ:Fin 25)=1 := rfl
theorem asNumeral25_2 : ((0:Fin 23).succ.succ:Fin 25)=2 := rfl
theorem asNumeral25_3 : ((0:Fin 22).succ.succ.succ:Fin 25)=3 := rfl
theorem asNumeral25_4 : ((0:Fin 21).succ.succ.succ.succ:Fin 25)=4 := rfl
theorem asNumeral25_5 : ((0:Fin 20).succ.succ.succ.succ.succ:Fin 25)=5 := rfl
theorem asNumeral25_6 : ((0:Fin 19).succ.succ.succ.succ.succ.succ:Fin 25)=6 := rfl
theorem asNumeral25_7 : ((0:Fin 18).succ.succ.succ.succ.succ.succ.succ:Fin 25)=7 := rfl
theorem asNumeral25_8 : ((0:Fin 17).succ.succ.succ.succ.succ.succ.succ.succ:Fin 25)=8 := rfl
theorem asNumeral25_9 : ((0:Fin 16).succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 25)=9 := rfl
theorem asNumeral25_10 : ((0:Fin 15).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 25)=10 := rfl
theorem asNumeral25_11 : ((0:Fin 14).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 25)=11 := rfl
theorem asNumeral25_12 : ((0:Fin 13).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 25)=12 := rfl
theorem asNumeral25_13 : ((0:Fin 12).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 25)=13 := rfl
theorem asNumeral25_14 : ((0:Fin 11).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 25)=14 := rfl
theorem asNumeral25_15 : ((0:Fin 10).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 25)=15 := rfl
theorem asNumeral25_16 : ((0:Fin 9).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 25)=16 := rfl
theorem asNumeral25_17 : ((0:Fin 8).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 25)=17 := rfl
theorem asNumeral25_18 : ((0:Fin 7).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 25)=18 := rfl
theorem asNumeral25_19 : ((0:Fin 6).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 25)=19 := rfl
theorem asNumeral25_20 : ((0:Fin 5).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 25)=20 := rfl
theorem asNumeral25_21 : ((0:Fin 4).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 25)=21 := rfl
theorem asNumeral25_22 : ((0:Fin 3).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 25)=22 := rfl
theorem asNumeral25_23 : ((0:Fin 2).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 25)=23 := rfl
theorem asNumeral25_24 : ((0:Fin 1).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 25)=24 := rfl
theorem asNumeral27_1 : ((0:Fin 26).succ:Fin 27)=1 := rfl
theorem asNumeral27_2 : ((0:Fin 25).succ.succ:Fin 27)=2 := rfl
theorem asNumeral27_3 : ((0:Fin 24).succ.succ.succ:Fin 27)=3 := rfl
theorem asNumeral27_4 : ((0:Fin 23).succ.succ.succ.succ:Fin 27)=4 := rfl
theorem asNumeral27_5 : ((0:Fin 22).succ.succ.succ.succ.succ:Fin 27)=5 := rfl
theorem asNumeral27_6 : ((0:Fin 21).succ.succ.succ.succ.succ.succ:Fin 27)=6 := rfl
theorem asNumeral27_7 : ((0:Fin 20).succ.succ.succ.succ.succ.succ.succ:Fin 27)=7 := rfl
theorem asNumeral27_8 : ((0:Fin 19).succ.succ.succ.succ.succ.succ.succ.succ:Fin 27)=8 := rfl
theorem asNumeral27_9 : ((0:Fin 18).succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 27)=9 := rfl
theorem asNumeral27_10 : ((0:Fin 17).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 27)=10 := rfl
theorem asNumeral27_11 : ((0:Fin 16).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 27)=11 := rfl
theorem asNumeral27_12 : ((0:Fin 15).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 27)=12 := rfl
theorem asNumeral27_13 : ((0:Fin 14).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 27)=13 := rfl
theorem asNumeral27_14 : ((0:Fin 13).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 27)=14 := rfl
theorem asNumeral27_15 : ((0:Fin 12).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 27)=15 := rfl
theorem asNumeral27_16 : ((0:Fin 11).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 27)=16 := rfl
theorem asNumeral27_17 : ((0:Fin 10).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 27)=17 := rfl
theorem asNumeral27_18 : ((0:Fin 9).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 27)=18 := rfl
theorem asNumeral27_19 : ((0:Fin 8).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 27)=19 := rfl
theorem asNumeral27_20 : ((0:Fin 7).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 27)=20 := rfl
theorem asNumeral27_21 : ((0:Fin 6).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 27)=21 := rfl
theorem asNumeral27_22 : ((0:Fin 5).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 27)=22 := rfl
theorem asNumeral27_23 : ((0:Fin 4).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 27)=23 := rfl
theorem asNumeral27_24 : ((0:Fin 3).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 27)=24 := rfl
theorem asNumeral27_25 : ((0:Fin 2).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 27)=25 := rfl
theorem asNumeral27_26 : ((0:Fin 1).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 27)=26 := rfl
theorem asNumeral29_1 : ((0:Fin 28).succ:Fin 29)=1 := rfl
theorem asNumeral29_2 : ((0:Fin 27).succ.succ:Fin 29)=2 := rfl
theorem asNumeral29_3 : ((0:Fin 26).succ.succ.succ:Fin 29)=3 := rfl
theorem asNumeral29_4 : ((0:Fin 25).succ.succ.succ.succ:Fin 29)=4 := rfl
theorem asNumeral29_5 : ((0:Fin 24).succ.succ.succ.succ.succ:Fin 29)=5 := rfl
theorem asNumeral29_6 : ((0:Fin 23).succ.succ.succ.succ.succ.succ:Fin 29)=6 := rfl
theorem asNumeral29_7 : ((0:Fin 22).succ.succ.succ.succ.succ.succ.succ:Fin 29)=7 := rfl
theorem asNumeral29_8 : ((0:Fin 21).succ.succ.succ.succ.succ.succ.succ.succ:Fin 29)=8 := rfl
theorem asNumeral29_9 : ((0:Fin 20).succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 29)=9 := rfl
theorem asNumeral29_10 : ((0:Fin 19).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 29)=10 := rfl
theorem asNumeral29_11 : ((0:Fin 18).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 29)=11 := rfl
theorem asNumeral29_12 : ((0:Fin 17).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 29)=12 := rfl
theorem asNumeral29_13 : ((0:Fin 16).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 29)=13 := rfl
theorem asNumeral29_14 : ((0:Fin 15).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 29)=14 := rfl
theorem asNumeral29_15 : ((0:Fin 14).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 29)=15 := rfl
theorem asNumeral29_16 : ((0:Fin 13).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 29)=16 := rfl
theorem asNumeral29_17 : ((0:Fin 12).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 29)=17 := rfl
theorem asNumeral29_18 : ((0:Fin 11).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 29)=18 := rfl
theorem asNumeral29_19 : ((0:Fin 10).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 29)=19 := rfl
theorem asNumeral29_20 : ((0:Fin 9).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 29)=20 := rfl
theorem asNumeral29_21 : ((0:Fin 8).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 29)=21 := rfl
theorem asNumeral29_22 : ((0:Fin 7).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 29)=22 := rfl
theorem asNumeral29_23 : ((0:Fin 6).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 29)=23 := rfl
theorem asNumeral29_24 : ((0:Fin 5).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 29)=24 := rfl
theorem asNumeral29_25 : ((0:Fin 4).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 29)=25 := rfl
theorem asNumeral29_26 : ((0:Fin 3).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 29)=26 := rfl
theorem asNumeral29_27 : ((0:Fin 2).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 29)=27 := rfl
theorem asNumeral29_28 : ((0:Fin 1).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 29)=28 := rfl
theorem asNumeral30_1 : ((0:Fin 29).succ:Fin 30)=1 := rfl
theorem asNumeral30_2 : ((0:Fin 28).succ.succ:Fin 30)=2 := rfl
theorem asNumeral30_3 : ((0:Fin 27).succ.succ.succ:Fin 30)=3 := rfl
theorem asNumeral30_4 : ((0:Fin 26).succ.succ.succ.succ:Fin 30)=4 := rfl
theorem asNumeral30_5 : ((0:Fin 25).succ.succ.succ.succ.succ:Fin 30)=5 := rfl
theorem asNumeral30_6 : ((0:Fin 24).succ.succ.succ.succ.succ.succ:Fin 30)=6 := rfl
theorem asNumeral30_7 : ((0:Fin 23).succ.succ.succ.succ.succ.succ.succ:Fin 30)=7 := rfl
theorem asNumeral30_8 : ((0:Fin 22).succ.succ.succ.succ.succ.succ.succ.succ:Fin 30)=8 := rfl
theorem asNumeral30_9 : ((0:Fin 21).succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 30)=9 := rfl
theorem asNumeral30_10 : ((0:Fin 20).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 30)=10 := rfl
theorem asNumeral30_11 : ((0:Fin 19).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 30)=11 := rfl
theorem asNumeral30_12 : ((0:Fin 18).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 30)=12 := rfl
theorem asNumeral30_13 : ((0:Fin 17).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 30)=13 := rfl
theorem asNumeral30_14 : ((0:Fin 16).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 30)=14 := rfl
theorem asNumeral30_15 : ((0:Fin 15).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 30)=15 := rfl
theorem asNumeral30_16 : ((0:Fin 14).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 30)=16 := rfl
theorem asNumeral30_17 : ((0:Fin 13).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 30)=17 := rfl
theorem asNumeral30_18 : ((0:Fin 12).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 30)=18 := rfl
theorem asNumeral30_19 : ((0:Fin 11).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 30)=19 := rfl
theorem asNumeral30_20 : ((0:Fin 10).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 30)=20 := rfl
theorem asNumeral30_21 : ((0:Fin 9).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 30)=21 := rfl
theorem asNumeral30_22 : ((0:Fin 8).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 30)=22 := rfl
theorem asNumeral30_23 : ((0:Fin 7).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 30)=23 := rfl
theorem asNumeral30_24 : ((0:Fin 6).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 30)=24 := rfl
theorem asNumeral30_25 : ((0:Fin 5).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 30)=25 := rfl
theorem asNumeral30_26 : ((0:Fin 4).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 30)=26 := rfl
theorem asNumeral30_27 : ((0:Fin 3).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 30)=27 := rfl
theorem asNumeral30_28 : ((0:Fin 2).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 30)=28 := rfl
theorem asNumeral30_29 : ((0:Fin 1).succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ:Fin 30)=29 := rfl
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
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint1
