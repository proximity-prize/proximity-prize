import ProximityPrize.SubmissionLower.Window7049B501

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 28000
namespace Koala7049
open Koala7000.Plucker.Sliced
open Koala7000.MiddleBanks
open Koala7014.ReverseCheck Koala7014.Bezout4Cap Koala7014.CascadePair.Surface
open Koala7039 Koala7049.Facts
namespace Bank501
namespace Route4
def v : Class4 := ((0,0,0,0),0)
def W := fitWindow W0 153 53 7
def D := rowSet W v
def b := zone W.hi v
def t1 : Pass := ⟨⟨⟨219,298,96,96,44,76,230⟩,27⟩,[⟨⟨182,248,80,80,37,76,230⟩,9⟩, ⟨⟨178,242,78,78,36,76,230⟩,7⟩],[⟨⟨221,300,97,97,45,76,230⟩,28⟩],6⟩
def t2 : Pass := ⟨⟨⟨189,257,83,83,39,35,251⟩,38⟩,[⟨⟨176,239,77,77,37,32,230⟩,26⟩, ⟨⟨170,232,74,74,35,32,230⟩,21⟩],[⟨⟨220,299,97,97,46,35,251⟩,64⟩],22⟩
private theorem h1 : ∀ x ∈ t1.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe0, (List.forall_mem_cons.mpr ⟨probe2, (List.forall_mem_cons.mpr ⟨probe7, (List.forall_mem_cons.mpr ⟨probe3, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h2 : ∀ x ∈ t2.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe4, (List.forall_mem_cons.mpr ⟨probe8, (List.forall_mem_cons.mpr ⟨probe9, (List.forall_mem_cons.mpr ⟨probe6, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
theorem c2 : Credit W b D 22 0 := .last (by decide +kernel)
private theorem c1 : Credit W b D 6 73389804377000000 := .hop (s := t2) (t := 0) h2 (by decide +kernel) c2
private theorem c0 : Credit W b D 2 152342216717000000 := .hop (s := t1) (t := 73389804377000000) h1 (by decide +kernel) c1
theorem std : Standard W b D 2 152342216717000000 214735265962000000 := by decide +kernel
theorem boxes : Reserve W b D 2 214735265962000000 0 2 D.z.cap.1.1 D.z.cap.1.2.2.2 :=
  Reserve.byW (x₀ := 50)
    (Reserve.byD (x₀ := 151)
      (Reserve.free (by decide +kernel))
      (Reserve.byW (x₀ := 26)
        (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
        (Reserve.byW (x₀ := 38)
          (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
          (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))))
    (Reserve.byD (x₀ := 151)
      (Reserve.byD (x₀ := 75)
        (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
        (Reserve.byD (x₀ := 113)
          (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
          (Reserve.byW (x₀ := 74)
            (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
            (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))))
      (Reserve.byW (x₀ := 74)
        (Reserve.byD (x₀ := 227)
          (Reserve.byW (x₀ := 62)
            (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
            (Reserve.byD (x₀ := 189)
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))))
          (Reserve.byW (x₀ := 62)
            (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
            (Reserve.byW (x₀ := 68)
              (Reserve.byD (x₀ := 265)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
              (Reserve.byD (x₀ := 265)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.byW (x₀ := 71)
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                  (Reserve.byD (x₀ := 284)
                    (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                    (Reserve.byD (x₀ := 293)
                      (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                      (Reserve.pay c2 (by decide +kernel) (by decide +kernel)))))))))
        (Reserve.byD (x₀ := 227)
          (Reserve.byD (x₀ := 189)
            (Reserve.byW (x₀ := 86)
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
              (Reserve.pay c2 (by decide +kernel) (by decide +kernel)))
            (Reserve.byW (x₀ := 86)
              (Reserve.byW (x₀ := 80)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.byD (x₀ := 208)
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                  (Reserve.byW (x₀ := 83)
                    (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                    (Reserve.pay c2 (by decide +kernel) (by decide +kernel)))))
              (Reserve.pay c2 (by decide +kernel) (by decide +kernel))))
          (Reserve.byW (x₀ := 86)
            (Reserve.byD (x₀ := 265)
              (Reserve.byW (x₀ := 80)
                (Reserve.byD (x₀ := 246)
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                  (Reserve.byW (x₀ := 77)
                    (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                    (Reserve.byD (x₀ := 256)
                      (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                      (Reserve.pay c2 (by decide +kernel) (by decide +kernel)))))
                (Reserve.byD (x₀ := 246)
                  (Reserve.byW (x₀ := 83)
                    (Reserve.byD (x₀ := 237)
                      (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                      (Reserve.byW (x₀ := 82)
                        (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                        (Reserve.pay c2 (by decide +kernel) (by decide +kernel))))
                    (Reserve.pay c2 (by decide +kernel) (by decide +kernel)))
                  (Reserve.byW (x₀ := 83)
                    (Reserve.byD (x₀ := 256)
                      (Reserve.byD (x₀ := 251)
                        (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                        (Reserve.byW (x₀ := 82)
                          (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                          (Reserve.pay c2 (by decide +kernel) (by decide +kernel))))
                      (Reserve.byW (x₀ := 82)
                        (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                        (Reserve.pay c2 (by decide +kernel) (by decide +kernel))))
                    (Reserve.pay c2 (by decide +kernel) (by decide +kernel)))))
              (Reserve.byW (x₀ := 80)
                (Reserve.byD (x₀ := 284)
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel)))
                (Reserve.byD (x₀ := 284)
                  (Reserve.byW (x₀ := 83)
                    (Reserve.byD (x₀ := 275)
                      (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                      (Reserve.pay c2 (by decide +kernel) (by decide +kernel)))
                    (Reserve.pay c2 (by decide +kernel) (by decide +kernel)))
                  (Reserve.byW (x₀ := 83)
                    (Reserve.byD (x₀ := 293)
                      (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                      (Reserve.pay c2 (by decide +kernel) (by decide +kernel)))
                    (Reserve.pay c2 (by decide +kernel) (by decide +kernel))))))
            (Reserve.pay c2 (by decide +kernel) (by decide +kernel))))))
theorem paid : Plane W0 v 0 153 53 203 65 :=
  BillBox.done ⟨7,214735265962000000,⟨_,_,c0,std,boxes⟩,by decide +kernel⟩
end Route4
end Bank501

end Koala7049
