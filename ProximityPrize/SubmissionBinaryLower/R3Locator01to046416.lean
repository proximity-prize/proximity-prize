import ProximityPrize.SubmissionBinaryLower.R3LocatorBase6416
namespace ProximityPrize.SubmissionBinaryLower.R3Locator6416
open Polynomial B6401Params ProximityPrize.Benchmark
set_option Elab.async false
set_option maxHeartbeats 350000
attribute [local irreducible] subDomPoly Ndom
def tab1 : List BF64 := [(BF64.ofBitVec 0x1#64),(BF64.ofBitVec 0x1#64)]

private theorem ev1 : lin (RingHom.id BF64) tab0 (BF64.ofBitVec (BitVec.ofNat 64 (2^0)))=(BF64.ofBitVec 0x1#64) := by
  exact (evStep (BF64.ofBitVec 0x1#64) (BF64.ofBitVec 0x1#64) (BF64.ofBitVec 0x1#64) (BF64.ofBitVec 0x0#64) (BF64.ofBitVec 0x1#64) _ (by decide +kernel) (by rfl) (by decide +kernel))
private theorem num1 : blend (BF64.ofBitVec 0x1#64) 0 tab0=tab1 := by
  exact (blendStep (BF64.ofBitVec 0x1#64) (BF64.ofBitVec 0x0#64) (BF64.ofBitVec 0x1#64) (BF64.ofBitVec 0x1#64) (BF64.ofBitVec 0x1#64) _ _ (by decide +kernel) (by decide +kernel) (by rfl))
theorem id1 : subDomPoly 1 (by decide)=L tab1 := by
  rw [←num1]
  exact lstep 0 (by decide) _ _ id0 ev1
def tab2 : List BF64 := [(BF64.ofBitVec 0x6#64),(BF64.ofBitVec 0x7#64),(BF64.ofBitVec 0x1#64)]

private theorem ev2 : lin (RingHom.id BF64) tab1 (BF64.ofBitVec (BitVec.ofNat 64 (2^1)))=(BF64.ofBitVec 0x6#64) := by
  exact (evStep (BF64.ofBitVec 0x1#64) (BF64.ofBitVec 0x2#64) (BF64.ofBitVec 0x4#64) (BF64.ofBitVec 0x4#64) (BF64.ofBitVec 0x6#64) _ (by decide +kernel) (evStep (BF64.ofBitVec 0x1#64) (BF64.ofBitVec 0x4#64) (BF64.ofBitVec 0x10#64) (BF64.ofBitVec 0x0#64) (BF64.ofBitVec 0x4#64) _ (by decide +kernel) (by rfl) (by decide +kernel)) (by decide +kernel))
private theorem num2 : blend (BF64.ofBitVec 0x6#64) 0 tab1=tab2 := by
  exact (blendStep (BF64.ofBitVec 0x6#64) (BF64.ofBitVec 0x0#64) (BF64.ofBitVec 0x1#64) (BF64.ofBitVec 0x1#64) (BF64.ofBitVec 0x6#64) _ _ (by decide +kernel) (by decide +kernel) (blendStep (BF64.ofBitVec 0x6#64) (BF64.ofBitVec 0x1#64) (BF64.ofBitVec 0x1#64) (BF64.ofBitVec 0x1#64) (BF64.ofBitVec 0x7#64) _ _ (by decide +kernel) (by decide +kernel) (by rfl)))
theorem id2 : subDomPoly 2 (by decide)=L tab2 := by
  rw [←num2]
  exact lstep 1 (by decide) _ _ id1 ev2
def tab3 : List BF64 := [(BF64.ofBitVec 0x770#64),(BF64.ofBitVec 0x60c#64),(BF64.ofBitVec 0x17d#64),(BF64.ofBitVec 0x1#64)]

private theorem ev3 : lin (RingHom.id BF64) tab2 (BF64.ofBitVec (BitVec.ofNat 64 (2^2)))=(BF64.ofBitVec 0x168#64) := by
  exact (evStep (BF64.ofBitVec 0x6#64) (BF64.ofBitVec 0x4#64) (BF64.ofBitVec 0x10#64) (BF64.ofBitVec 0x170#64) (BF64.ofBitVec 0x168#64) _ (by decide +kernel) (evStep (BF64.ofBitVec 0x7#64) (BF64.ofBitVec 0x10#64) (BF64.ofBitVec 0x100#64) (BF64.ofBitVec 0x100#64) (BF64.ofBitVec 0x170#64) _ (by decide +kernel) (evStep (BF64.ofBitVec 0x1#64) (BF64.ofBitVec 0x100#64) (BF64.ofBitVec 0x10000#64) (BF64.ofBitVec 0x0#64) (BF64.ofBitVec 0x100#64) _ (by decide +kernel) (by rfl) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
private theorem num3 : blend (BF64.ofBitVec 0x168#64) 0 tab2=tab3 := by
  exact (blendStep (BF64.ofBitVec 0x168#64) (BF64.ofBitVec 0x0#64) (BF64.ofBitVec 0x6#64) (BF64.ofBitVec 0x14#64) (BF64.ofBitVec 0x770#64) _ _ (by decide +kernel) (by decide +kernel) (blendStep (BF64.ofBitVec 0x168#64) (BF64.ofBitVec 0x14#64) (BF64.ofBitVec 0x7#64) (BF64.ofBitVec 0x15#64) (BF64.ofBitVec 0x60c#64) _ _ (by decide +kernel) (by decide +kernel) (blendStep (BF64.ofBitVec 0x168#64) (BF64.ofBitVec 0x15#64) (BF64.ofBitVec 0x1#64) (BF64.ofBitVec 0x1#64) (BF64.ofBitVec 0x17d#64) _ _ (by decide +kernel) (by decide +kernel) (by rfl))))
theorem id3 : subDomPoly 3 (by decide)=L tab3 := by
  rw [←num3]
  exact lstep 2 (by decide) _ _ id2 ev3
def tab4 : List BF64 := [(BF64.ofBitVec 0x7152a3800#64),(BF64.ofBitVec 0x6798cf300#64),(BF64.ofBitVec 0x16db1b6d0#64),(BF64.ofBitVec 0x1177dd1#64),(BF64.ofBitVec 0x1#64)]

private theorem ev4 : lin (RingHom.id BF64) tab3 (BF64.ofBitVec (BitVec.ofNat 64 (2^3)))=(BF64.ofBitVec 0x1166880#64) := by
  exact (evStep (BF64.ofBitVec 0x770#64) (BF64.ofBitVec 0x8#64) (BF64.ofBitVec 0x40#64) (BF64.ofBitVec 0x1165300#64) (BF64.ofBitVec 0x1166880#64) _ (by decide +kernel) (evStep (BF64.ofBitVec 0x60c#64) (BF64.ofBitVec 0x40#64) (BF64.ofBitVec 0x1000#64) (BF64.ofBitVec 0x117d000#64) (BF64.ofBitVec 0x1165300#64) _ (by decide +kernel) (evStep (BF64.ofBitVec 0x17d#64) (BF64.ofBitVec 0x1000#64) (BF64.ofBitVec 0x1000000#64) (BF64.ofBitVec 0x1000000#64) (BF64.ofBitVec 0x117d000#64) _ (by decide +kernel) (evStep (BF64.ofBitVec 0x1#64) (BF64.ofBitVec 0x1000000#64) (BF64.ofBitVec 0x1000000000000#64) (BF64.ofBitVec 0x0#64) (BF64.ofBitVec 0x1000000#64) _ (by decide +kernel) (by rfl) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel))
private theorem num4 : blend (BF64.ofBitVec 0x1166880#64) 0 tab3=tab4 := by
  exact (blendStep (BF64.ofBitVec 0x1166880#64) (BF64.ofBitVec 0x0#64) (BF64.ofBitVec 0x770#64) (BF64.ofBitVec 0x151500#64) (BF64.ofBitVec 0x7152a3800#64) _ _ (by decide +kernel) (by decide +kernel) (blendStep (BF64.ofBitVec 0x1166880#64) (BF64.ofBitVec 0x151500#64) (BF64.ofBitVec 0x60c#64) (BF64.ofBitVec 0x140050#64) (BF64.ofBitVec 0x6798cf300#64) _ _ (by decide +kernel) (by decide +kernel) (blendStep (BF64.ofBitVec 0x1166880#64) (BF64.ofBitVec 0x140050#64) (BF64.ofBitVec 0x17d#64) (BF64.ofBitVec 0x11551#64) (BF64.ofBitVec 0x16db1b6d0#64) _ _ (by decide +kernel) (by decide +kernel) (blendStep (BF64.ofBitVec 0x1166880#64) (BF64.ofBitVec 0x11551#64) (BF64.ofBitVec 0x1#64) (BF64.ofBitVec 0x1#64) (BF64.ofBitVec 0x1177dd1#64) _ _ (by decide +kernel) (by decide +kernel) (by rfl)))))
theorem id4 : subDomPoly 4 (by decide)=L tab4 := by
  rw [←num4]
  exact lstep 3 (by decide) _ _ id3 ev4
end ProximityPrize.SubmissionBinaryLower.R3Locator6416
