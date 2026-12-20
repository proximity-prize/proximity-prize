import ProximityPrize.SubmissionLower.MiddleDimensions7045W23
import ProximityPrize.SubmissionLower.W23JointClasses7045

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 65000000
set_option maxRecDepth 40000

namespace Koala7039

open Koala7000.MiddleBanks Koala7014.ReverseCheck Koala7014.Bezout4Cap Koala7000.Cascade26A
open Koala7014.CascadePair.Surface



private def jointW23Path : List Stage := [
    ⟨⟨157, 214, 69, 69, 32, 69, 139⟩, 4, 2, false⟩,
    ⟨⟨148, 202, 64, 64, 32, 47, 143⟩, 9, 3, false⟩,
    ⟨⟨146, 199, 63, 63, 29, 36, 147⟩, 14, 4, false⟩,
    ⟨⟨143, 195, 60, 60, 29, 34, 174⟩, 18, 5, false⟩,
    ⟨⟨131, 178, 56, 56, 26, 25, 155⟩, 19, 6, false⟩,
    ⟨⟨133, 182, 55, 55, 21, 23, 167⟩, 21, 7, true⟩,
    ⟨⟨114, 156, 47, 47, 17, 17, 143⟩, 17, 8, true⟩,
    ⟨⟨102, 140, 42, 42, 16, 14, 134⟩, 16, 9, true⟩,
    ⟨⟨95, 130, 38, 37, 14, 14, 146⟩, 14, 10, true⟩,
    ⟨⟨87, 119, 36, 36, 13, 11, 128⟩, 13, 11, true⟩,
    ⟨⟨83, 113, 34, 34, 13, 8, 107⟩, 13, 12, true⟩,
    ⟨⟨79, 108, 32, 32, 12, 7, 102⟩, 12, 13, true⟩,
    ⟨⟨76, 104, 31, 31, 13, 7, 110⟩, 13, 14, true⟩,
    ⟨⟨72, 99, 29, 29, 12, 7, 118⟩, 12, 15, true⟩,
    ⟨⟨76, 104, 30, 30, 13, 7, 125⟩, 14, 16, true⟩,
    ⟨⟨68, 93, 28, 28, 12, 6, 117⟩, 12, 17, true⟩,
    ⟨⟨72, 99, 29, 29, 12, 6, 125⟩, 14, 18, true⟩,
    ⟨⟨66, 90, 27, 27, 12, 5, 111⟩, 12, 19, true⟩,
    ⟨⟨64, 88, 25, 25, 11, 5, 119⟩, 11, 20, true⟩,
    ⟨⟨61, 84, 24, 24, 10, 5, 124⟩, 10, 21, true⟩,
    ⟨⟨63, 86, 26, 26, 12, 5, 128⟩, 12, 22, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 5, 136⟩, 13, 23, true⟩,
    ⟨⟨61, 84, 24, 24, 10, 5, 142⟩, 11, 24, true⟩,
    ⟨⟨61, 83, 24, 24, 10, 4, 118⟩, 11, 25, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 5, 154⟩, 14, 26, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 127⟩, 13, 27, true⟩,
    ⟨⟨60, 82, 24, 24, 11, 4, 133⟩, 12, 28, true⟩,
    ⟨⟨66, 90, 26, 26, 11, 4, 138⟩, 15, 29, true⟩,
    ⟨⟨63, 86, 25, 25, 12, 4, 143⟩, 14, 30, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 144⟩, 14, 31, true⟩,
    ⟨⟨60, 82, 23, 23, 10, 4, 151⟩, 12, 32, true⟩,
    ⟨⟨61, 83, 24, 24, 10, 4, 154⟩, 13, 33, true⟩,
    ⟨⟨64, 88, 25, 25, 11, 4, 158⟩, 15, 34, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 165⟩, 15, 35, true⟩,
    ⟨⟨57, 78, 23, 23, 10, 3, 128⟩, 12, 36, true⟩,
    ⟨⟨61, 84, 24, 24, 10, 4, 176⟩, 14, 37, true⟩,
    ⟨⟨61, 83, 24, 24, 10, 3, 136⟩, 14, 39, true⟩]

private theorem jointW23Path_ready : ∀ s ∈ jointW23Path, scopedReady win704523 s := by
  intro s hs
  simp only [jointW23Path, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨w23_7045_stage0, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage1, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage2, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage3, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage4, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage5, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage6, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage7, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage8, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage9, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage10, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage11, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage12, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage13, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage14, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage15, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage16, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage17, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage18, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage19, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage20, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage21, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage22, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage23, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage24, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage25, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage26, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage27, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage28, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage29, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage30, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage31, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage32, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage33, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage34, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage35, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage36, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩

private theorem jointSumStep (f b c : ℕ) (s : Stage) (ss tt : List Stage)
    (hlist : tt = s :: ss)
    (hfirst : toll win704523.skI.g f s.next
      (jointSingletonStage win704523 w23JointLow w23JointX w23JointY w23JointX s ss) ≤ b)
    (htail : jointSingletonPrice win704523 w23JointLow w23JointX w23JointY w23JointX s.next ss ≤ c) :
    jointSingletonPrice win704523 w23JointLow w23JointX w23JointY w23JointX f tt ≤ b + c := by
  subst tt
  exact Nat.add_le_add hfirst htail

private theorem jointPrice37 : jointSingletonPrice win704523 w23JointLow
    w23JointX w23JointY w23JointX 39 (jointW23Path.drop 37) ≤ 0 := by decide +kernel

private theorem jointToll36 : toll win704523.skI.g 37 39
    (jointSingletonStage win704523 w23JointLow w23JointX w23JointY w23JointX
      ⟨⟨61,83,24,24,10,3,136⟩,14,39,true⟩ (jointW23Path.drop 37)) ≤ 469640985479726 := by decide +kernel

private theorem jointPrice36 : jointSingletonPrice win704523 w23JointLow
    w23JointX w23JointY w23JointX 37 (jointW23Path.drop 36) ≤ 469640985479726 := by
  exact jointSumStep 37 469640985479726 0 ⟨⟨61,83,24,24,10,3,136⟩,14,39,true⟩
    (jointW23Path.drop 37) (jointW23Path.drop 36) rfl jointToll36 jointPrice37

private theorem jointToll35 : toll win704523.skI.g 36 37
    (jointSingletonStage win704523 w23JointLow w23JointX w23JointY w23JointX
      ⟨⟨61,84,24,24,10,4,176⟩,14,37,true⟩ (jointW23Path.drop 36)) ≤ 243667262573853 := by decide +kernel

private theorem jointPrice35 : jointSingletonPrice win704523 w23JointLow
    w23JointX w23JointY w23JointX 36 (jointW23Path.drop 35) ≤ 713308248053579 := by
  exact jointSumStep 36 243667262573853 469640985479726 ⟨⟨61,84,24,24,10,4,176⟩,14,37,true⟩
    (jointW23Path.drop 36) (jointW23Path.drop 35) rfl jointToll35 jointPrice36

private theorem jointToll34 : toll win704523.skI.g 35 36
    (jointSingletonStage win704523 w23JointLow w23JointX w23JointY w23JointX
      ⟨⟨57,78,23,23,10,3,128⟩,12,36,true⟩ (jointW23Path.drop 35)) ≤ 247913253074096 := by decide +kernel

private theorem jointPrice34 : jointSingletonPrice win704523 w23JointLow
    w23JointX w23JointY w23JointX 35 (jointW23Path.drop 34) ≤ 961221501127675 := by
  exact jointSumStep 35 247913253074096 713308248053579 ⟨⟨57,78,23,23,10,3,128⟩,12,36,true⟩
    (jointW23Path.drop 35) (jointW23Path.drop 34) rfl jointToll34 jointPrice35

private theorem jointToll33 : toll win704523.skI.g 34 35
    (jointSingletonStage win704523 w23JointLow w23JointX w23JointY w23JointX
      ⟨⟨63,86,25,25,11,4,165⟩,15,35,true⟩ (jointW23Path.drop 34)) ≤ 252518986177621 := by decide +kernel

private theorem jointPrice33 : jointSingletonPrice win704523 w23JointLow
    w23JointX w23JointY w23JointX 34 (jointW23Path.drop 33) ≤ 1213740487305296 := by
  exact jointSumStep 34 252518986177621 961221501127675 ⟨⟨63,86,25,25,11,4,165⟩,15,35,true⟩
    (jointW23Path.drop 34) (jointW23Path.drop 33) rfl jointToll33 jointPrice34

private theorem jointToll32 : toll win704523.skI.g 33 34
    (jointSingletonStage win704523 w23JointLow w23JointX w23JointY w23JointX
      ⟨⟨64,88,25,25,11,4,158⟩,15,34,true⟩ (jointW23Path.drop 33)) ≤ 259650237328353 := by decide +kernel

private theorem jointPrice32 : jointSingletonPrice win704523 w23JointLow
    w23JointX w23JointY w23JointX 33 (jointW23Path.drop 32) ≤ 1473390724633649 := by
  exact jointSumStep 33 259650237328353 1213740487305296 ⟨⟨64,88,25,25,11,4,158⟩,15,34,true⟩
    (jointW23Path.drop 33) (jointW23Path.drop 32) rfl jointToll32 jointPrice33

private theorem jointToll31 : toll win704523.skI.g 32 33
    (jointSingletonStage win704523 w23JointLow w23JointX w23JointY w23JointX
      ⟨⟨61,83,24,24,10,4,154⟩,13,33,true⟩ (jointW23Path.drop 32)) ≤ 260662244073344 := by decide +kernel

private theorem jointPrice31 : jointSingletonPrice win704523 w23JointLow
    w23JointX w23JointY w23JointX 32 (jointW23Path.drop 31) ≤ 1734052968706993 := by
  exact jointSumStep 32 260662244073344 1473390724633649 ⟨⟨61,83,24,24,10,4,154⟩,13,33,true⟩
    (jointW23Path.drop 32) (jointW23Path.drop 31) rfl jointToll31 jointPrice32

private theorem jointToll30 : toll win704523.skI.g 31 32
    (jointSingletonStage win704523 w23JointLow w23JointX w23JointY w23JointX
      ⟨⟨60,82,23,23,10,4,151⟩,12,32,true⟩ (jointW23Path.drop 31)) ≤ 262662356744822 := by decide +kernel

private theorem jointPrice30 : jointSingletonPrice win704523 w23JointLow
    w23JointX w23JointY w23JointX 31 (jointW23Path.drop 30) ≤ 1996715325451815 := by
  exact jointSumStep 31 262662356744822 1734052968706993 ⟨⟨60,82,23,23,10,4,151⟩,12,32,true⟩
    (jointW23Path.drop 31) (jointW23Path.drop 30) rfl jointToll30 jointPrice31

private theorem jointToll29 : toll win704523.skI.g 30 31
    (jointSingletonStage win704523 w23JointLow w23JointX w23JointY w23JointX
      ⟨⟨63,86,25,25,11,4,144⟩,14,31,true⟩ (jointW23Path.drop 30)) ≤ 271980435521867 := by decide +kernel

private theorem jointPrice29 : jointSingletonPrice win704523 w23JointLow
    w23JointX w23JointY w23JointX 30 (jointW23Path.drop 29) ≤ 2268695760973682 := by
  exact jointSumStep 30 271980435521867 1996715325451815 ⟨⟨63,86,25,25,11,4,144⟩,14,31,true⟩
    (jointW23Path.drop 30) (jointW23Path.drop 29) rfl jointToll29 jointPrice30

private theorem jointToll28 : toll win704523.skI.g 29 30
    (jointSingletonStage win704523 w23JointLow w23JointX w23JointY w23JointX
      ⟨⟨63,86,25,25,12,4,143⟩,14,30,true⟩ (jointW23Path.drop 29)) ≤ 275417581581666 := by decide +kernel

private theorem jointPrice28 : jointSingletonPrice win704523 w23JointLow
    w23JointX w23JointY w23JointX 29 (jointW23Path.drop 28) ≤ 2544113342555348 := by
  exact jointSumStep 29 275417581581666 2268695760973682 ⟨⟨63,86,25,25,12,4,143⟩,14,30,true⟩
    (jointW23Path.drop 29) (jointW23Path.drop 28) rfl jointToll28 jointPrice29

private theorem jointToll27 : toll win704523.skI.g 28 29
    (jointSingletonStage win704523 w23JointLow w23JointX w23JointY w23JointX
      ⟨⟨66,90,26,26,11,4,138⟩,15,29,true⟩ (jointW23Path.drop 28)) ≤ 282082799935663 := by decide +kernel

private theorem jointPrice27 : jointSingletonPrice win704523 w23JointLow
    w23JointX w23JointY w23JointX 28 (jointW23Path.drop 27) ≤ 2826196142491011 := by
  exact jointSumStep 28 282082799935663 2544113342555348 ⟨⟨66,90,26,26,11,4,138⟩,15,29,true⟩
    (jointW23Path.drop 28) (jointW23Path.drop 27) rfl jointToll27 jointPrice28

private theorem jointToll26 : toll win704523.skI.g 27 28
    (jointSingletonStage win704523 w23JointLow w23JointX w23JointY w23JointX
      ⟨⟨60,82,24,24,11,4,133⟩,12,28,true⟩ (jointW23Path.drop 27)) ≤ 285491242841277 := by decide +kernel

private theorem jointPrice26 : jointSingletonPrice win704523 w23JointLow
    w23JointX w23JointY w23JointX 27 (jointW23Path.drop 26) ≤ 3111687385332288 := by
  exact jointSumStep 27 285491242841277 2826196142491011 ⟨⟨60,82,24,24,11,4,133⟩,12,28,true⟩
    (jointW23Path.drop 27) (jointW23Path.drop 26) rfl jointToll26 jointPrice27

private theorem jointToll25 : toll win704523.skI.g 26 27
    (jointSingletonStage win704523 w23JointLow w23JointX w23JointY w23JointX
      ⟨⟨63,86,25,25,11,4,127⟩,13,27,true⟩ (jointW23Path.drop 26)) ≤ 294274870839917 := by decide +kernel

private theorem jointPrice25 : jointSingletonPrice win704523 w23JointLow
    w23JointX w23JointY w23JointX 26 (jointW23Path.drop 25) ≤ 3405962256172205 := by
  exact jointSumStep 26 294274870839917 3111687385332288 ⟨⟨63,86,25,25,11,4,127⟩,13,27,true⟩
    (jointW23Path.drop 26) (jointW23Path.drop 25) rfl jointToll25 jointPrice26

private theorem jointToll24 : toll win704523.skI.g 25 26
    (jointSingletonStage win704523 w23JointLow w23JointX w23JointY w23JointX
      ⟨⟨65,89,26,26,11,5,154⟩,14,26,true⟩ (jointW23Path.drop 25)) ≤ 299800052085522 := by decide +kernel

private theorem jointPrice24 : jointSingletonPrice win704523 w23JointLow
    w23JointX w23JointY w23JointX 25 (jointW23Path.drop 24) ≤ 3705762308257727 := by
  exact jointSumStep 25 299800052085522 3405962256172205 ⟨⟨65,89,26,26,11,5,154⟩,14,26,true⟩
    (jointW23Path.drop 25) (jointW23Path.drop 24) rfl jointToll24 jointPrice25

private theorem jointToll23 : toll win704523.skI.g 24 25
    (jointSingletonStage win704523 w23JointLow w23JointX w23JointY w23JointX
      ⟨⟨61,83,24,24,10,4,118⟩,11,25,true⟩ (jointW23Path.drop 24)) ≤ 309921479785559 := by decide +kernel

private theorem jointPrice23 : jointSingletonPrice win704523 w23JointLow
    w23JointX w23JointY w23JointX 24 (jointW23Path.drop 23) ≤ 4015683788043286 := by
  exact jointSumStep 24 309921479785559 3705762308257727 ⟨⟨61,83,24,24,10,4,118⟩,11,25,true⟩
    (jointW23Path.drop 24) (jointW23Path.drop 23) rfl jointToll23 jointPrice24

private theorem jointToll22 : toll win704523.skI.g 23 24
    (jointSingletonStage win704523 w23JointLow w23JointX w23JointY w23JointX
      ⟨⟨61,84,24,24,10,5,142⟩,11,24,true⟩ (jointW23Path.drop 23)) ≤ 313989240307271 := by decide +kernel

private theorem jointPrice22 : jointSingletonPrice win704523 w23JointLow
    w23JointX w23JointY w23JointX 23 (jointW23Path.drop 22) ≤ 4329673028350557 := by
  exact jointSumStep 23 313989240307271 4015683788043286 ⟨⟨61,84,24,24,10,5,142⟩,11,24,true⟩
    (jointW23Path.drop 23) (jointW23Path.drop 22) rfl jointToll22 jointPrice23

private theorem jointToll21 : toll win704523.skI.g 22 23
    (jointSingletonStage win704523 w23JointLow w23JointX w23JointY w23JointX
      ⟨⟨65,89,26,26,11,5,136⟩,13,23,true⟩ (jointW23Path.drop 22)) ≤ 323237571925577 := by decide +kernel

private theorem jointPrice21 : jointSingletonPrice win704523 w23JointLow
    w23JointX w23JointY w23JointX 22 (jointW23Path.drop 21) ≤ 4652910600276134 := by
  exact jointSumStep 22 323237571925577 4329673028350557 ⟨⟨65,89,26,26,11,5,136⟩,13,23,true⟩
    (jointW23Path.drop 22) (jointW23Path.drop 21) rfl jointToll21 jointPrice22

private theorem jointToll20 : toll win704523.skI.g 21 22
    (jointSingletonStage win704523 w23JointLow w23JointX w23JointY w23JointX
      ⟨⟨63,86,26,26,12,5,128⟩,12,22,true⟩ (jointW23Path.drop 21)) ≤ 343192332422941 := by decide +kernel

private theorem jointPrice20 : jointSingletonPrice win704523 w23JointLow
    w23JointX w23JointY w23JointX 21 (jointW23Path.drop 20) ≤ 4996102932699075 := by
  exact jointSumStep 21 343192332422941 4652910600276134 ⟨⟨63,86,26,26,12,5,128⟩,12,22,true⟩
    (jointW23Path.drop 21) (jointW23Path.drop 20) rfl jointToll20 jointPrice21

private theorem jointToll19 : toll win704523.skI.g 20 21
    (jointSingletonStage win704523 w23JointLow w23JointX w23JointY w23JointX
      ⟨⟨61,84,24,24,10,5,124⟩,10,21,true⟩ (jointW23Path.drop 20)) ≤ 345819853166249 := by decide +kernel

private theorem jointPrice19 : jointSingletonPrice win704523 w23JointLow
    w23JointX w23JointY w23JointX 20 (jointW23Path.drop 19) ≤ 5341922785865324 := by
  exact jointSumStep 20 345819853166249 4996102932699075 ⟨⟨61,84,24,24,10,5,124⟩,10,21,true⟩
    (jointW23Path.drop 20) (jointW23Path.drop 19) rfl jointToll19 jointPrice20

private theorem jointToll18 : toll win704523.skI.g 19 20
    (jointSingletonStage win704523 w23JointLow w23JointX w23JointY w23JointX
      ⟨⟨64,88,25,25,11,5,119⟩,11,20,true⟩ (jointW23Path.drop 19)) ≤ 357328274053722 := by decide +kernel

private theorem jointPrice18 : jointSingletonPrice win704523 w23JointLow
    w23JointX w23JointY w23JointX 19 (jointW23Path.drop 18) ≤ 5699251059919046 := by
  exact jointSumStep 19 357328274053722 5341922785865324 ⟨⟨64,88,25,25,11,5,119⟩,11,20,true⟩
    (jointW23Path.drop 19) (jointW23Path.drop 18) rfl jointToll18 jointPrice19

private theorem jointToll17 : toll win704523.skI.g 18 19
    (jointSingletonStage win704523 w23JointLow w23JointX w23JointY w23JointX
      ⟨⟨66,90,27,27,12,5,111⟩,12,19,true⟩ (jointW23Path.drop 18)) ≤ 381462558822594 := by decide +kernel

private theorem jointPrice17 : jointSingletonPrice win704523 w23JointLow
    w23JointX w23JointY w23JointX 18 (jointW23Path.drop 17) ≤ 6080713618741640 := by
  exact jointSumStep 18 381462558822594 5699251059919046 ⟨⟨66,90,27,27,12,5,111⟩,12,19,true⟩
    (jointW23Path.drop 18) (jointW23Path.drop 17) rfl jointToll17 jointPrice18

private theorem jointToll16 : toll win704523.skI.g 17 18
    (jointSingletonStage win704523 w23JointLow w23JointX w23JointY w23JointX
      ⟨⟨72,99,29,29,12,6,125⟩,14,18,true⟩ (jointW23Path.drop 17)) ≤ 401886417885014 := by decide +kernel

private theorem jointPrice16 : jointSingletonPrice win704523 w23JointLow
    w23JointX w23JointY w23JointX 17 (jointW23Path.drop 16) ≤ 6482600036626654 := by
  exact jointSumStep 17 401886417885014 6080713618741640 ⟨⟨72,99,29,29,12,6,125⟩,14,18,true⟩
    (jointW23Path.drop 17) (jointW23Path.drop 16) rfl jointToll16 jointPrice17

private theorem jointToll15 : toll win704523.skI.g 16 17
    (jointSingletonStage win704523 w23JointLow w23JointX w23JointY w23JointX
      ⟨⟨68,93,28,28,12,6,117⟩,12,17,true⟩ (jointW23Path.drop 16)) ≤ 420668897468540 := by decide +kernel

private theorem jointPrice15 : jointSingletonPrice win704523 w23JointLow
    w23JointX w23JointY w23JointX 16 (jointW23Path.drop 15) ≤ 6903268934095194 := by
  exact jointSumStep 16 420668897468540 6482600036626654 ⟨⟨68,93,28,28,12,6,117⟩,12,17,true⟩
    (jointW23Path.drop 16) (jointW23Path.drop 15) rfl jointToll15 jointPrice16

private theorem jointToll14 : toll win704523.skI.g 15 16
    (jointSingletonStage win704523 w23JointLow w23JointX w23JointY w23JointX
      ⟨⟨76,104,30,30,13,7,125⟩,14,16,true⟩ (jointW23Path.drop 15)) ≤ 456590770376006 := by decide +kernel

private theorem jointPrice14 : jointSingletonPrice win704523 w23JointLow
    w23JointX w23JointY w23JointX 15 (jointW23Path.drop 14) ≤ 7359859704471200 := by
  exact jointSumStep 15 456590770376006 6903268934095194 ⟨⟨76,104,30,30,13,7,125⟩,14,16,true⟩
    (jointW23Path.drop 15) (jointW23Path.drop 14) rfl jointToll14 jointPrice15

private theorem jointToll13 : toll win704523.skI.g 14 15
    (jointSingletonStage win704523 w23JointLow w23JointX w23JointY w23JointX
      ⟨⟨72,99,29,29,12,7,118⟩,12,15,true⟩ (jointW23Path.drop 14)) ≤ 475136413147437 := by decide +kernel

private theorem jointPrice13 : jointSingletonPrice win704523 w23JointLow
    w23JointX w23JointY w23JointX 14 (jointW23Path.drop 13) ≤ 7834996117618637 := by
  exact jointSumStep 14 475136413147437 7359859704471200 ⟨⟨72,99,29,29,12,7,118⟩,12,15,true⟩
    (jointW23Path.drop 14) (jointW23Path.drop 13) rfl jointToll13 jointPrice14

private theorem jointToll12 : toll win704523.skI.g 13 14
    (jointSingletonStage win704523 w23JointLow w23JointX w23JointY w23JointX
      ⟨⟨76,104,31,31,13,7,110⟩,13,14,true⟩ (jointW23Path.drop 13)) ≤ 518200027536228 := by decide +kernel

private theorem jointPrice12 : jointSingletonPrice win704523 w23JointLow
    w23JointX w23JointY w23JointX 13 (jointW23Path.drop 12) ≤ 8353196145154865 := by
  exact jointSumStep 13 518200027536228 7834996117618637 ⟨⟨76,104,31,31,13,7,110⟩,13,14,true⟩
    (jointW23Path.drop 13) (jointW23Path.drop 12) rfl jointToll12 jointPrice13

private theorem jointToll11 : toll win704523.skI.g 12 13
    (jointSingletonStage win704523 w23JointLow w23JointX w23JointY w23JointX
      ⟨⟨79,108,32,32,12,7,102⟩,12,13,true⟩ (jointW23Path.drop 12)) ≤ 597747757586714 := by decide +kernel

private theorem jointPrice11 : jointSingletonPrice win704523 w23JointLow
    w23JointX w23JointY w23JointX 12 (jointW23Path.drop 11) ≤ 8950943902741579 := by
  exact jointSumStep 12 597747757586714 8353196145154865 ⟨⟨79,108,32,32,12,7,102⟩,12,13,true⟩
    (jointW23Path.drop 12) (jointW23Path.drop 11) rfl jointToll11 jointPrice12

private theorem jointToll10 : toll win704523.skI.g 11 12
    (jointSingletonStage win704523 w23JointLow w23JointX w23JointY w23JointX
      ⟨⟨83,113,34,34,13,8,107⟩,13,12,true⟩ (jointW23Path.drop 11)) ≤ 728632986659770 := by decide +kernel

private theorem jointPrice10 : jointSingletonPrice win704523 w23JointLow
    w23JointX w23JointY w23JointX 11 (jointW23Path.drop 10) ≤ 9679576889401349 := by
  exact jointSumStep 11 728632986659770 8950943902741579 ⟨⟨83,113,34,34,13,8,107⟩,13,12,true⟩
    (jointW23Path.drop 11) (jointW23Path.drop 10) rfl jointToll10 jointPrice11

private theorem jointToll9 : toll win704523.skI.g 10 11
    (jointSingletonStage win704523 w23JointLow w23JointX w23JointY w23JointX
      ⟨⟨87,119,36,36,13,11,128⟩,13,11,true⟩ (jointW23Path.drop 10)) ≤ 914816761654280 := by decide +kernel

private theorem jointPrice9 : jointSingletonPrice win704523 w23JointLow
    w23JointX w23JointY w23JointX 10 (jointW23Path.drop 9) ≤ 10594393651055629 := by
  exact jointSumStep 10 914816761654280 9679576889401349 ⟨⟨87,119,36,36,13,11,128⟩,13,11,true⟩
    (jointW23Path.drop 10) (jointW23Path.drop 9) rfl jointToll9 jointPrice10

private theorem jointToll8 : toll win704523.skI.g 9 10
    (jointSingletonStage win704523 w23JointLow w23JointX w23JointY w23JointX
      ⟨⟨95,130,38,37,14,14,146⟩,14,10,true⟩ (jointW23Path.drop 9)) ≤ 1238190594480772 := by decide +kernel

private theorem jointPrice8 : jointSingletonPrice win704523 w23JointLow
    w23JointX w23JointY w23JointX 9 (jointW23Path.drop 8) ≤ 11832584245536401 := by
  exact jointSumStep 9 1238190594480772 10594393651055629 ⟨⟨95,130,38,37,14,14,146⟩,14,10,true⟩
    (jointW23Path.drop 9) (jointW23Path.drop 8) rfl jointToll8 jointPrice9

private theorem jointToll7 : toll win704523.skI.g 8 9
    (jointSingletonStage win704523 w23JointLow w23JointX w23JointY w23JointX
      ⟨⟨102,140,42,42,16,14,134⟩,16,9,true⟩ (jointW23Path.drop 8)) ≤ 1823654092693414 := by decide +kernel

private theorem jointPrice7 : jointSingletonPrice win704523 w23JointLow
    w23JointX w23JointY w23JointX 8 (jointW23Path.drop 7) ≤ 13656238338229815 := by
  exact jointSumStep 8 1823654092693414 11832584245536401 ⟨⟨102,140,42,42,16,14,134⟩,16,9,true⟩
    (jointW23Path.drop 8) (jointW23Path.drop 7) rfl jointToll7 jointPrice8

private theorem jointToll6 : toll win704523.skI.g 7 8
    (jointSingletonStage win704523 w23JointLow w23JointX w23JointY w23JointX
      ⟨⟨114,156,47,47,17,17,143⟩,17,8,true⟩ (jointW23Path.drop 7)) ≤ 2793610252918511 := by decide +kernel

private theorem jointPrice6 : jointSingletonPrice win704523 w23JointLow
    w23JointX w23JointY w23JointX 7 (jointW23Path.drop 6) ≤ 16449848591148326 := by
  exact jointSumStep 7 2793610252918511 13656238338229815 ⟨⟨114,156,47,47,17,17,143⟩,17,8,true⟩
    (jointW23Path.drop 7) (jointW23Path.drop 6) rfl jointToll6 jointPrice7

private theorem jointToll5 : toll win704523.skI.g 6 7
    (jointSingletonStage win704523 w23JointLow w23JointX w23JointY w23JointX
      ⟨⟨133,182,55,55,21,23,167⟩,21,7,true⟩ (jointW23Path.drop 6)) ≤ 5191007452609754 := by decide +kernel

private theorem jointPrice5 : jointSingletonPrice win704523 w23JointLow
    w23JointX w23JointY w23JointX 6 (jointW23Path.drop 5) ≤ 21640856043758080 := by
  exact jointSumStep 6 5191007452609754 16449848591148326 ⟨⟨133,182,55,55,21,23,167⟩,21,7,true⟩
    (jointW23Path.drop 6) (jointW23Path.drop 5) rfl jointToll5 jointPrice6

private theorem jointToll4 : toll win704523.skI.g 5 6
    (jointSingletonStage win704523 w23JointLow w23JointX w23JointY w23JointX
      ⟨⟨131,178,56,56,26,25,155⟩,19,6,false⟩ (jointW23Path.drop 5)) ≤ 8149016721223162 := by decide +kernel

private theorem jointPrice4 : jointSingletonPrice win704523 w23JointLow
    w23JointX w23JointY w23JointX 5 (jointW23Path.drop 4) ≤ 29789872764981242 := by
  exact jointSumStep 5 8149016721223162 21640856043758080 ⟨⟨131,178,56,56,26,25,155⟩,19,6,false⟩
    (jointW23Path.drop 5) (jointW23Path.drop 4) rfl jointToll4 jointPrice5

private theorem jointToll3 : toll win704523.skI.g 4 5
    (jointSingletonStage win704523 w23JointLow w23JointX w23JointY w23JointX
      ⟨⟨143,195,60,60,29,34,174⟩,18,5,false⟩ (jointW23Path.drop 4)) ≤ 10070304468712572 := by decide +kernel

private theorem jointPrice3 : jointSingletonPrice win704523 w23JointLow
    w23JointX w23JointY w23JointX 4 (jointW23Path.drop 3) ≤ 39860177233693814 := by
  exact jointSumStep 4 10070304468712572 29789872764981242 ⟨⟨143,195,60,60,29,34,174⟩,18,5,false⟩
    (jointW23Path.drop 4) (jointW23Path.drop 3) rfl jointToll3 jointPrice4

private theorem jointToll2 : toll win704523.skI.g 3 4
    (jointSingletonStage win704523 w23JointLow w23JointX w23JointY w23JointX
      ⟨⟨146,199,63,63,29,36,147⟩,14,4,false⟩ (jointW23Path.drop 3)) ≤ 15721911572537742 := by decide +kernel

private theorem jointPrice2 : jointSingletonPrice win704523 w23JointLow
    w23JointX w23JointY w23JointX 3 (jointW23Path.drop 2) ≤ 55582088806231556 := by
  exact jointSumStep 3 15721911572537742 39860177233693814 ⟨⟨146,199,63,63,29,36,147⟩,14,4,false⟩
    (jointW23Path.drop 3) (jointW23Path.drop 2) rfl jointToll2 jointPrice3

private theorem jointToll1 : toll win704523.skI.g 2 3
    (jointSingletonStage win704523 w23JointLow w23JointX w23JointY w23JointX
      ⟨⟨148,202,64,64,32,47,143⟩,9,3,false⟩ (jointW23Path.drop 2)) ≤ 22626417690388441 := by decide +kernel

private theorem jointPrice1 : jointSingletonPrice win704523 w23JointLow
    w23JointX w23JointY w23JointX 2 (jointW23Path.drop 1) ≤ 78208506496619997 := by
  exact jointSumStep 2 22626417690388441 55582088806231556 ⟨⟨148,202,64,64,32,47,143⟩,9,3,false⟩
    (jointW23Path.drop 2) (jointW23Path.drop 1) rfl jointToll1 jointPrice2

private theorem jointToll0 : toll win704523.skI.g 1 2
    (jointSingletonStage win704523 w23JointLow w23JointX w23JointY w23JointX
      ⟨⟨157,214,69,69,32,69,139⟩,4,2,false⟩ (jointW23Path.drop 1)) ≤ 47397434797486355 := by decide +kernel

private theorem jointPrice0 : jointSingletonPrice win704523 w23JointLow
    w23JointX w23JointY w23JointX 1 (jointW23Path.drop 0) ≤ 125605941294106352 := by
  exact jointSumStep 1 47397434797486355 78208506496619997 ⟨⟨157,214,69,69,32,69,139⟩,4,2,false⟩
    (jointW23Path.drop 1) (jointW23Path.drop 0) rfl jointToll0 jointPrice1

private theorem jointOpening : staticPrice win704523 +
    cost (xPlan win704523) (.custom 11 2 4) +
    singletonFee (pricing (xPlan win704523)) w23JointX w23JointY w23JointX ≤ 136072408160157041 := by
  decide +kernel

private theorem jointTotal :
    jointSingletonTotal win704523 (.custom 11 2 4) w23JointLow w23JointX w23JointY w23JointX
      jointW23Path ≤ middleCap :=
  (Nat.add_le_add jointOpening jointPrice0).trans (by decide +kernel)

theorem w23_joint_numeric : ∃ ss, (∀ s ∈ ss, scopedReady win704523 s) ∧
    scopedListOK win704523 .plain win704523.skI.A ss ∧
    jointSingletonChecks win704523 w23JointLow w23JointX w23JointY w23JointX ss ∧
    singletonGuards (pricing (xPlan win704523)) w23JointX w23JointY w23JointX ∧
    checks (xPlan win704523) (.custom 11 2 4) ∧
    jointSingletonTotal win704523 (.custom 11 2 4) w23JointLow w23JointX w23JointY w23JointX ss ≤ middleCap := by
  refine ⟨jointW23Path, jointW23Path_ready, ?_, by decide +kernel, by decide +kernel,
    by decide +kernel, jointTotal⟩
  unfold jointW23Path
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w23_joint_numeric

private def w23OldPairPath : List Stage := [
    ⟨⟨157, 214, 69, 69, 33, 69, 139⟩, 4, 2, false⟩,
    ⟨⟨149, 203, 64, 64, 31, 55, 167⟩, 9, 3, false⟩,
    ⟨⟨136, 185, 58, 58, 28, 34, 139⟩, 12, 4, false⟩,
    ⟨⟨138, 188, 59, 59, 28, 31, 159⟩, 17, 5, false⟩,
    ⟨⟨127, 173, 54, 54, 26, 26, 161⟩, 18, 6, false⟩,
    ⟨⟨133, 182, 55, 55, 21, 23, 167⟩, 21, 7, true⟩,
    ⟨⟨114, 156, 47, 47, 17, 17, 143⟩, 17, 8, true⟩,
    ⟨⟨102, 140, 42, 42, 16, 14, 134⟩, 16, 9, true⟩,
    ⟨⟨95, 130, 38, 37, 14, 14, 146⟩, 14, 10, true⟩,
    ⟨⟨87, 119, 36, 36, 13, 11, 128⟩, 13, 11, true⟩,
    ⟨⟨83, 113, 34, 34, 13, 8, 107⟩, 13, 12, true⟩,
    ⟨⟨79, 108, 32, 32, 12, 7, 102⟩, 12, 13, true⟩,
    ⟨⟨76, 104, 31, 31, 13, 7, 110⟩, 13, 14, true⟩,
    ⟨⟨72, 99, 29, 29, 12, 7, 118⟩, 12, 15, true⟩,
    ⟨⟨76, 104, 30, 30, 13, 7, 125⟩, 14, 16, true⟩,
    ⟨⟨68, 93, 28, 28, 12, 6, 117⟩, 12, 17, true⟩,
    ⟨⟨72, 99, 29, 29, 12, 6, 125⟩, 14, 18, true⟩,
    ⟨⟨66, 90, 27, 27, 12, 5, 111⟩, 12, 19, true⟩,
    ⟨⟨64, 88, 25, 25, 11, 5, 119⟩, 11, 20, true⟩,
    ⟨⟨61, 84, 24, 24, 10, 5, 124⟩, 10, 21, true⟩,
    ⟨⟨63, 86, 26, 26, 12, 5, 128⟩, 12, 22, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 5, 136⟩, 13, 23, true⟩,
    ⟨⟨61, 84, 24, 24, 10, 5, 142⟩, 11, 24, true⟩,
    ⟨⟨61, 83, 24, 24, 10, 4, 118⟩, 11, 25, true⟩,
    ⟨⟨65, 89, 26, 26, 11, 5, 154⟩, 14, 26, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 127⟩, 13, 27, true⟩,
    ⟨⟨60, 82, 24, 24, 11, 4, 133⟩, 12, 28, true⟩,
    ⟨⟨66, 90, 26, 26, 11, 4, 138⟩, 15, 29, true⟩,
    ⟨⟨63, 86, 25, 25, 12, 4, 143⟩, 14, 30, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 144⟩, 14, 31, true⟩,
    ⟨⟨60, 82, 23, 23, 10, 4, 151⟩, 12, 32, true⟩,
    ⟨⟨61, 83, 24, 24, 10, 4, 154⟩, 13, 33, true⟩,
    ⟨⟨64, 88, 25, 25, 11, 4, 158⟩, 15, 34, true⟩,
    ⟨⟨63, 86, 25, 25, 11, 4, 165⟩, 15, 35, true⟩,
    ⟨⟨57, 78, 23, 23, 10, 3, 128⟩, 12, 36, true⟩,
    ⟨⟨61, 84, 24, 24, 10, 4, 176⟩, 14, 37, true⟩,
    ⟨⟨61, 83, 24, 24, 10, 3, 136⟩, 14, 39, true⟩]

private theorem w23OldPairPath_ready : ∀ s ∈ w23OldPairPath, scopedReady win704523 s := by
  intro s hs
  simp only [w23OldPairPath, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨w23_7045_stage40, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage37, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage41, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage39, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage42, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage5, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage6, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage7, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage8, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage9, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage10, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage11, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage12, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage13, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage14, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage15, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage16, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage17, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage18, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage19, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage20, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage21, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage22, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage23, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage24, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage25, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage26, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage27, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage28, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage29, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage30, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage31, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage32, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage33, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage34, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage35, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩
  · exact ⟨⟨w23_7045_stage36, by decide +kernel⟩, by unfold Chamber4; decide +kernel⟩

theorem w23_double_pencil : scopedFeasible win704523 (.custom 11 2 4) 27760000000000000 := by
  refine ⟨w23OldPairPath, w23OldPairPath_ready, ?_, by decide +kernel, by decide +kernel⟩
  unfold w23OldPairPath
  simp only [scopedListOK]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms w23_double_pencil

end Koala7039
