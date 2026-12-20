import ProximityPrize.SubmissionLower.Window7049B876

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 28000
namespace Koala7049
open Koala7000.Plucker.Sliced
open Koala7000.MiddleBanks
open Koala7014.ReverseCheck Koala7014.Bezout4Cap Koala7014.CascadePair.Surface
open Koala7039 Koala7049.Facts
namespace Bank876
namespace Route0
def v : Class4 := ((0,0,0,0),0)
def W := fitWindow W0 0 0 5
def D := rowSet W v
def b := zone W.hi v
def t1 : Pass := ⟨⟨⟨188,255,83,83,39,99,199⟩,5⟩,[⟨⟨180,245,78,78,37,100,201⟩,3⟩, ⟨⟨175,238,76,76,35,99,199⟩,2⟩],[⟨⟨188,255,83,83,39,99,199⟩,5⟩],2⟩
def t2 : Pass := ⟨⟨⟨185,252,81,81,38,66,200⟩,12⟩,[⟨⟨169,230,74,74,34,66,200⟩,7⟩, ⟨⟨162,221,71,71,33,66,199⟩,5⟩],[⟨⟨185,252,81,81,38,66,200⟩,12⟩],4⟩
def t3 : Pass := ⟨⟨⟨185,251,81,81,38,41,209⟩,25⟩,[⟨⟨154,209,67,67,31,39,199⟩,11⟩, ⟨⟨143,195,62,62,29,39,199⟩,7⟩],[⟨⟨186,253,82,82,38,43,219⟩,26⟩],5⟩
def t4 : Pass := ⟨⟨⟨175,238,76,76,35,36,221⟩,25⟩,[⟨⟨147,200,63,63,29,33,203⟩,11⟩, ⟨⟨141,192,61,61,28,32,197⟩,9⟩],[⟨⟨187,254,82,82,38,39,239⟩,32⟩],6⟩
def t5 : Pass := ⟨⟨⟨167,227,73,73,34,30,216⟩,25⟩,[⟨⟨153,209,66,66,31,28,202⟩,17⟩, ⟨⟨146,199,64,64,30,28,201⟩,14⟩],[⟨⟨187,255,82,82,37,33,237⟩,37⟩],10⟩
def t6 : Pass := ⟨⟨⟨158,215,69,69,32,21,241⟩,31⟩,[⟨⟨144,196,62,62,29,19,219⟩,21⟩, ⟨⟨138,188,59,59,28,18,208⟩,17⟩],[⟨⟨186,253,82,82,38,22,252⟩,52⟩],12⟩
def t7 : Pass := ⟨⟨⟨151,206,66,66,31,18,246⟩,30⟩,[],[⟨⟨187,255,81,81,38,18,246⟩,57⟩],21⟩
private theorem h1 : ∀ x ∈ t1.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe0, (List.forall_mem_cons.mpr ⟨probe1, (List.forall_mem_cons.mpr ⟨probe2, (List.forall_mem_cons.mpr ⟨probe0, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h2 : ∀ x ∈ t2.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe3, (List.forall_mem_cons.mpr ⟨probe4, (List.forall_mem_cons.mpr ⟨probe5, (List.forall_mem_cons.mpr ⟨probe3, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h3 : ∀ x ∈ t3.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe6, (List.forall_mem_cons.mpr ⟨probe7, (List.forall_mem_cons.mpr ⟨probe8, (List.forall_mem_cons.mpr ⟨probe9, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h4 : ∀ x ∈ t4.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe10, (List.forall_mem_cons.mpr ⟨probe11, (List.forall_mem_cons.mpr ⟨probe12, (List.forall_mem_cons.mpr ⟨probe13, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h5 : ∀ x ∈ t5.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe14, (List.forall_mem_cons.mpr ⟨probe15, (List.forall_mem_cons.mpr ⟨probe16, (List.forall_mem_cons.mpr ⟨probe17, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h6 : ∀ x ∈ t6.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe18, (List.forall_mem_cons.mpr ⟨probe19, (List.forall_mem_cons.mpr ⟨probe20, (List.forall_mem_cons.mpr ⟨probe21, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h7 : ∀ x ∈ t7.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe22, (List.forall_mem_cons.mpr ⟨probe23, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)
theorem c7 : Credit W b D 21 0 := .last (by decide +kernel)
private theorem c6 : Credit W b D 12 25610922167000000 := .hop (s := t7) (t := 0) h7 (by decide +kernel) c7
private theorem c5 : Credit W b D 10 34155732502000000 := .hop (s := t6) (t := 25610922167000000) h6 (by decide +kernel) c6
private theorem c4 : Credit W b D 6 58866125197000000 := .hop (s := t5) (t := 34155732502000000) h5 (by decide +kernel) c5
private theorem c3 : Credit W b D 5 68684361759000000 := .hop (s := t4) (t := 58866125197000000) h4 (by decide +kernel) c4
private theorem c2 : Credit W b D 4 81674893796000000 := .hop (s := t3) (t := 68684361759000000) h3 (by decide +kernel) c3
private theorem c1 : Credit W b D 2 123808473201000000 := .hop (s := t2) (t := 81674893796000000) h2 (by decide +kernel) c2
private theorem c0 : Credit W b D 1 172947889952000000 := .hop (s := t1) (t := 123808473201000000) h1 (by decide +kernel) c1
theorem std : Standard W b D 1 172947889952000000 261253658163000000 := by decide +kernel
theorem boxes : Reserve W b D 1 261253658163000000 0 2 D.z.cap.1.1 D.z.cap.1.2.2.2 :=
  Reserve.byW (x₀ := 50)
    (Reserve.byD (x₀ := 153)
      (Reserve.free (by decide +kernel))
      (Reserve.byW (x₀ := 26)
        (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
        (Reserve.pay c1 (by decide +kernel) (by decide +kernel))))
    (Reserve.byD (x₀ := 153)
      (Reserve.byD (x₀ := 76)
        (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
        (Reserve.byD (x₀ := 115)
          (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
          (Reserve.byW (x₀ := 75)
            (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
            (Reserve.pay c2 (by decide +kernel) (by decide +kernel)))))
      (Reserve.byW (x₀ := 75)
        (Reserve.byD (x₀ := 230)
          (Reserve.byW (x₀ := 63)
            (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
            (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
          (Reserve.byW (x₀ := 63)
            (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
            (Reserve.byW (x₀ := 69)
              (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
              (Reserve.byD (x₀ := 268)
                (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c3 (by decide +kernel) (by decide +kernel))))))
        (Reserve.byD (x₀ := 230)
          (Reserve.byD (x₀ := 192)
            (Reserve.byW (x₀ := 87)
              (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
              (Reserve.pay c2 (by decide +kernel) (by decide +kernel)))
            (Reserve.byW (x₀ := 87)
              (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
              (Reserve.byD (x₀ := 211)
                (Reserve.pay c3 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c3 (by decide +kernel) (by decide +kernel)))))
          (Reserve.byW (x₀ := 87)
            (Reserve.byD (x₀ := 268)
              (Reserve.byW (x₀ := 81)
                (Reserve.pay c3 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c3 (by decide +kernel) (by decide +kernel)))
              (Reserve.byW (x₀ := 81)
                (Reserve.pay c4 (by decide +kernel) (by decide +kernel))
                (Reserve.byD (x₀ := 287)
                  (Reserve.pay c4 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c4 (by decide +kernel) (by decide +kernel)))))
            (Reserve.byD (x₀ := 268)
              (Reserve.byW (x₀ := 93)
                (Reserve.byD (x₀ := 249)
                  (Reserve.pay c4 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c4 (by decide +kernel) (by decide +kernel)))
                (Reserve.pay c7 (by decide +kernel) (by decide +kernel)))
              (Reserve.byW (x₀ := 93)
                (Reserve.byD (x₀ := 287)
                  (Reserve.byW (x₀ := 90)
                    (Reserve.pay c5 (by decide +kernel) (by decide +kernel))
                    (Reserve.pay c7 (by decide +kernel) (by decide +kernel)))
                  (Reserve.pay c5 (by decide +kernel) (by decide +kernel)))
                (Reserve.pay c7 (by decide +kernel) (by decide +kernel))))))))
theorem paid : Plane W0 v 0 0 0 177 28 :=
  BillBox.done ⟨5,261253658163000000,⟨_,_,c0,std,boxes⟩,by decide +kernel⟩
end Route0
namespace Route1
def v : Class4 := ((0,0,0,0),0)
def W := fitWindow W0 0 29 5
def D := rowSet W v
def b := zone W.hi v
def t1 : Pass := ⟨⟨⟨188,255,83,83,39,99,199⟩,5⟩,[⟨⟨180,245,78,78,37,100,201⟩,3⟩, ⟨⟨175,238,76,76,35,99,199⟩,2⟩],[⟨⟨188,255,83,83,39,99,199⟩,5⟩],2⟩
def t2 : Pass := ⟨⟨⟨185,252,81,81,38,66,200⟩,12⟩,[⟨⟨169,230,74,74,34,66,200⟩,7⟩, ⟨⟨162,221,71,71,33,66,199⟩,5⟩],[⟨⟨185,252,81,81,38,66,200⟩,12⟩],4⟩
def t3 : Pass := ⟨⟨⟨185,251,81,81,38,41,209⟩,25⟩,[⟨⟨154,209,67,67,31,39,199⟩,11⟩, ⟨⟨143,195,62,62,29,39,199⟩,7⟩],[⟨⟨186,253,82,82,38,43,219⟩,26⟩],5⟩
def t4 : Pass := ⟨⟨⟨175,238,76,76,35,36,221⟩,25⟩,[⟨⟨147,200,63,63,29,33,203⟩,11⟩, ⟨⟨136,185,59,59,27,32,196⟩,7⟩],[⟨⟨187,254,82,82,38,39,239⟩,32⟩],6⟩
def t5 : Pass := ⟨⟨⟨167,227,73,73,34,30,216⟩,25⟩,[⟨⟨153,209,66,66,31,28,202⟩,17⟩, ⟨⟨146,199,64,64,30,28,201⟩,14⟩],[⟨⟨187,255,82,82,37,33,237⟩,37⟩],10⟩
def t6 : Pass := ⟨⟨⟨158,215,69,69,32,21,241⟩,31⟩,[⟨⟨151,205,66,66,31,20,230⟩,26⟩, ⟨⟨138,188,59,59,28,18,208⟩,17⟩],[⟨⟨186,253,82,82,38,22,252⟩,52⟩],12⟩
def t7 : Pass := ⟨⟨⟨151,206,66,66,31,18,246⟩,30⟩,[⟨⟨146,199,63,63,29,17,233⟩,26⟩],[⟨⟨187,255,81,81,38,18,246⟩,57⟩],21⟩
private theorem h1 : ∀ x ∈ t1.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe0, (List.forall_mem_cons.mpr ⟨probe1, (List.forall_mem_cons.mpr ⟨probe2, (List.forall_mem_cons.mpr ⟨probe0, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h2 : ∀ x ∈ t2.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe3, (List.forall_mem_cons.mpr ⟨probe4, (List.forall_mem_cons.mpr ⟨probe5, (List.forall_mem_cons.mpr ⟨probe3, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h3 : ∀ x ∈ t3.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe6, (List.forall_mem_cons.mpr ⟨probe7, (List.forall_mem_cons.mpr ⟨probe8, (List.forall_mem_cons.mpr ⟨probe9, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h4 : ∀ x ∈ t4.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe10, (List.forall_mem_cons.mpr ⟨probe11, (List.forall_mem_cons.mpr ⟨probe24, (List.forall_mem_cons.mpr ⟨probe13, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h5 : ∀ x ∈ t5.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe14, (List.forall_mem_cons.mpr ⟨probe15, (List.forall_mem_cons.mpr ⟨probe16, (List.forall_mem_cons.mpr ⟨probe17, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h6 : ∀ x ∈ t6.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe18, (List.forall_mem_cons.mpr ⟨probe25, (List.forall_mem_cons.mpr ⟨probe20, (List.forall_mem_cons.mpr ⟨probe21, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h7 : ∀ x ∈ t7.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe22, (List.forall_mem_cons.mpr ⟨probe26, (List.forall_mem_cons.mpr ⟨probe23, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)
theorem c7 : Credit W b D 21 0 := .last (by decide +kernel)
private theorem c6 : Credit W b D 12 24150699430000000 := .hop (s := t7) (t := 0) h7 (by decide +kernel) c7
private theorem c5 : Credit W b D 10 32620853592000000 := .hop (s := t6) (t := 24150699430000000) h6 (by decide +kernel) c6
private theorem c4 : Credit W b D 6 57304344244000000 := .hop (s := t5) (t := 32620853592000000) h5 (by decide +kernel) c5
private theorem c3 : Credit W b D 5 66917857433000000 := .hop (s := t4) (t := 57304344244000000) h4 (by decide +kernel) c4
private theorem c2 : Credit W b D 4 79861320461000000 := .hop (s := t3) (t := 66917857433000000) h3 (by decide +kernel) c3
private theorem c1 : Credit W b D 2 121893354134000000 := .hop (s := t2) (t := 79861320461000000) h2 (by decide +kernel) c2
private theorem c0 : Credit W b D 1 171032618243000000 := .hop (s := t1) (t := 121893354134000000) h1 (by decide +kernel) c1
theorem std : Standard W b D 1 171032618243000000 233355402936000000 := by decide +kernel
theorem boxes : Reserve W b D 1 233355402936000000 0 2 D.z.cap.1.1 D.z.cap.1.2.2.2 :=
  Reserve.byW (x₀ := 50)
    (Reserve.byD (x₀ := 153)
      (Reserve.free (by decide +kernel))
      (Reserve.byW (x₀ := 26)
        (Reserve.byW (x₀ := 14)
          (Reserve.free (by decide +kernel))
          (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
        (Reserve.byW (x₀ := 38)
          (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
          (Reserve.byD (x₀ := 230)
            (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
            (Reserve.pay c1 (by decide +kernel) (by decide +kernel))))))
    (Reserve.byD (x₀ := 153)
      (Reserve.byD (x₀ := 76)
        (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
        (Reserve.byD (x₀ := 115)
          (Reserve.byW (x₀ := 75)
            (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
            (Reserve.pay c2 (by decide +kernel) (by decide +kernel)))
          (Reserve.byW (x₀ := 75)
            (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
            (Reserve.byD (x₀ := 134)
              (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
              (Reserve.pay c2 (by decide +kernel) (by decide +kernel))))))
      (Reserve.byW (x₀ := 75)
        (Reserve.byD (x₀ := 230)
          (Reserve.byW (x₀ := 63)
            (Reserve.byD (x₀ := 192)
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
              (Reserve.pay c2 (by decide +kernel) (by decide +kernel)))
            (Reserve.byD (x₀ := 192)
              (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
              (Reserve.byW (x₀ := 69)
                (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c2 (by decide +kernel) (by decide +kernel)))))
          (Reserve.byW (x₀ := 63)
            (Reserve.byW (x₀ := 57)
              (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
              (Reserve.byD (x₀ := 268)
                (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c2 (by decide +kernel) (by decide +kernel))))
            (Reserve.byW (x₀ := 69)
              (Reserve.byD (x₀ := 268)
                (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                (Reserve.byW (x₀ := 66)
                  (Reserve.pay c3 (by decide +kernel) (by decide +kernel))
                  (Reserve.byD (x₀ := 287)
                    (Reserve.pay c3 (by decide +kernel) (by decide +kernel))
                    (Reserve.pay c3 (by decide +kernel) (by decide +kernel)))))
              (Reserve.byD (x₀ := 268)
                (Reserve.byD (x₀ := 249)
                  (Reserve.pay c3 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c3 (by decide +kernel) (by decide +kernel)))
                (Reserve.byW (x₀ := 72)
                  (Reserve.pay c3 (by decide +kernel) (by decide +kernel))
                  (Reserve.byD (x₀ := 287)
                    (Reserve.pay c3 (by decide +kernel) (by decide +kernel))
                    (Reserve.byD (x₀ := 297)
                      (Reserve.pay c4 (by decide +kernel) (by decide +kernel))
                      (Reserve.pay c6 (by decide +kernel) (by decide +kernel)))))))))
        (Reserve.byD (x₀ := 230)
          (Reserve.byD (x₀ := 192)
            (Reserve.byW (x₀ := 87)
              (Reserve.byD (x₀ := 173)
                (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c2 (by decide +kernel) (by decide +kernel)))
              (Reserve.byD (x₀ := 173)
                (Reserve.pay c3 (by decide +kernel) (by decide +kernel))
                (Reserve.byW (x₀ := 93)
                  (Reserve.pay c3 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c7 (by decide +kernel) (by decide +kernel)))))
            (Reserve.byW (x₀ := 87)
              (Reserve.byW (x₀ := 81)
                (Reserve.byD (x₀ := 211)
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c3 (by decide +kernel) (by decide +kernel)))
                (Reserve.byD (x₀ := 211)
                  (Reserve.pay c3 (by decide +kernel) (by decide +kernel))
                  (Reserve.byW (x₀ := 84)
                    (Reserve.pay c3 (by decide +kernel) (by decide +kernel))
                    (Reserve.pay c4 (by decide +kernel) (by decide +kernel)))))
              (Reserve.byD (x₀ := 211)
                (Reserve.byW (x₀ := 93)
                  (Reserve.pay c4 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c7 (by decide +kernel) (by decide +kernel)))
                (Reserve.byW (x₀ := 93)
                  (Reserve.byW (x₀ := 90)
                    (Reserve.pay c4 (by decide +kernel) (by decide +kernel))
                    (Reserve.pay c7 (by decide +kernel) (by decide +kernel)))
                  (Reserve.pay c7 (by decide +kernel) (by decide +kernel))))))
          (Reserve.byW (x₀ := 87)
            (Reserve.byD (x₀ := 268)
              (Reserve.byW (x₀ := 81)
                (Reserve.byD (x₀ := 249)
                  (Reserve.byW (x₀ := 78)
                    (Reserve.pay c3 (by decide +kernel) (by decide +kernel))
                    (Reserve.byD (x₀ := 240)
                      (Reserve.pay c3 (by decide +kernel) (by decide +kernel))
                      (Reserve.pay c3 (by decide +kernel) (by decide +kernel))))
                  (Reserve.byW (x₀ := 78)
                    (Reserve.pay c3 (by decide +kernel) (by decide +kernel))
                    (Reserve.byD (x₀ := 259)
                      (Reserve.byD (x₀ := 254)
                        (Reserve.pay c3 (by decide +kernel) (by decide +kernel))
                        (Reserve.pay c3 (by decide +kernel) (by decide +kernel)))
                      (Reserve.byW (x₀ := 80)
                        (Reserve.pay c4 (by decide +kernel) (by decide +kernel))
                        (Reserve.pay c4 (by decide +kernel) (by decide +kernel))))))
                (Reserve.byD (x₀ := 249)
                  (Reserve.byW (x₀ := 84)
                    (Reserve.pay c4 (by decide +kernel) (by decide +kernel))
                    (Reserve.pay c4 (by decide +kernel) (by decide +kernel)))
                  (Reserve.byW (x₀ := 84)
                    (Reserve.byD (x₀ := 259)
                      (Reserve.pay c4 (by decide +kernel) (by decide +kernel))
                      (Reserve.pay c4 (by decide +kernel) (by decide +kernel)))
                    (Reserve.byD (x₀ := 259)
                      (Reserve.pay c4 (by decide +kernel) (by decide +kernel))
                      (Reserve.pay c5 (by decide +kernel) (by decide +kernel))))))
              (Reserve.byW (x₀ := 81)
                (Reserve.byD (x₀ := 287)
                  (Reserve.byW (x₀ := 78)
                    (Reserve.pay c4 (by decide +kernel) (by decide +kernel))
                    (Reserve.byD (x₀ := 278)
                      (Reserve.byW (x₀ := 80)
                        (Reserve.pay c4 (by decide +kernel) (by decide +kernel))
                        (Reserve.pay c4 (by decide +kernel) (by decide +kernel)))
                      (Reserve.byW (x₀ := 80)
                        (Reserve.byW (x₀ := 79)
                          (Reserve.pay c4 (by decide +kernel) (by decide +kernel))
                          (Reserve.pay c4 (by decide +kernel) (by decide +kernel)))
                        (Reserve.pay c4 (by decide +kernel) (by decide +kernel)))))
                  (Reserve.byW (x₀ := 78)
                    (Reserve.pay c4 (by decide +kernel) (by decide +kernel))
                    (Reserve.byD (x₀ := 297)
                      (Reserve.byW (x₀ := 80)
                        (Reserve.byW (x₀ := 79)
                          (Reserve.pay c4 (by decide +kernel) (by decide +kernel))
                          (Reserve.pay c5 (by decide +kernel) (by decide +kernel)))
                        (Reserve.pay c5 (by decide +kernel) (by decide +kernel)))
                      (Reserve.pay c6 (by decide +kernel) (by decide +kernel)))))
                (Reserve.byD (x₀ := 287)
                  (Reserve.byW (x₀ := 84)
                    (Reserve.byD (x₀ := 278)
                      (Reserve.byW (x₀ := 83)
                        (Reserve.pay c4 (by decide +kernel) (by decide +kernel))
                        (Reserve.byD (x₀ := 273)
                          (Reserve.pay c4 (by decide +kernel) (by decide +kernel))
                          (Reserve.pay c4 (by decide +kernel) (by decide +kernel))))
                      (Reserve.byW (x₀ := 83)
                        (Reserve.pay c4 (by decide +kernel) (by decide +kernel))
                        (Reserve.byD (x₀ := 283)
                          (Reserve.pay c4 (by decide +kernel) (by decide +kernel))
                          (Reserve.pay c5 (by decide +kernel) (by decide +kernel)))))
                    (Reserve.byD (x₀ := 278)
                      (Reserve.pay c5 (by decide +kernel) (by decide +kernel))
                      (Reserve.pay c5 (by decide +kernel) (by decide +kernel))))
                  (Reserve.byW (x₀ := 84)
                    (Reserve.byD (x₀ := 297)
                      (Reserve.byW (x₀ := 83)
                        (Reserve.pay c5 (by decide +kernel) (by decide +kernel))
                        (Reserve.byD (x₀ := 292)
                          (Reserve.pay c5 (by decide +kernel) (by decide +kernel))
                          (Reserve.pay c5 (by decide +kernel) (by decide +kernel))))
                      (Reserve.pay c6 (by decide +kernel) (by decide +kernel)))
                    (Reserve.byD (x₀ := 297)
                      (Reserve.pay c6 (by decide +kernel) (by decide +kernel))
                      (Reserve.pay c6 (by decide +kernel) (by decide +kernel)))))))
            (Reserve.byD (x₀ := 268)
              (Reserve.byW (x₀ := 93)
                (Reserve.byD (x₀ := 249)
                  (Reserve.byW (x₀ := 90)
                    (Reserve.byD (x₀ := 240)
                      (Reserve.pay c4 (by decide +kernel) (by decide +kernel))
                      (Reserve.pay c4 (by decide +kernel) (by decide +kernel)))
                    (Reserve.pay c7 (by decide +kernel) (by decide +kernel)))
                  (Reserve.byW (x₀ := 90)
                    (Reserve.byD (x₀ := 259)
                      (Reserve.byD (x₀ := 254)
                        (Reserve.byW (x₀ := 89)
                          (Reserve.pay c4 (by decide +kernel) (by decide +kernel))
                          (Reserve.pay c7 (by decide +kernel) (by decide +kernel)))
                        (Reserve.byW (x₀ := 89)
                          (Reserve.pay c4 (by decide +kernel) (by decide +kernel))
                          (Reserve.pay c7 (by decide +kernel) (by decide +kernel))))
                      (Reserve.byW (x₀ := 89)
                        (Reserve.byW (x₀ := 88)
                          (Reserve.pay c5 (by decide +kernel) (by decide +kernel))
                          (Reserve.byD (x₀ := 264)
                            (Reserve.pay c5 (by decide +kernel) (by decide +kernel))
                            (Reserve.pay c5 (by decide +kernel) (by decide +kernel))))
                        (Reserve.pay c7 (by decide +kernel) (by decide +kernel))))
                    (Reserve.pay c7 (by decide +kernel) (by decide +kernel))))
                (Reserve.pay c7 (by decide +kernel) (by decide +kernel)))
              (Reserve.byW (x₀ := 93)
                (Reserve.byD (x₀ := 287)
                  (Reserve.byW (x₀ := 90)
                    (Reserve.byD (x₀ := 278)
                      (Reserve.byD (x₀ := 273)
                        (Reserve.byW (x₀ := 89)
                          (Reserve.pay c5 (by decide +kernel) (by decide +kernel))
                          (Reserve.pay c7 (by decide +kernel) (by decide +kernel)))
                        (Reserve.byW (x₀ := 89)
                          (Reserve.pay c5 (by decide +kernel) (by decide +kernel))
                          (Reserve.pay c7 (by decide +kernel) (by decide +kernel))))
                      (Reserve.byW (x₀ := 89)
                        (Reserve.byW (x₀ := 88)
                          (Reserve.pay c5 (by decide +kernel) (by decide +kernel))
                          (Reserve.byD (x₀ := 283)
                            (Reserve.pay c5 (by decide +kernel) (by decide +kernel))
                            (Reserve.pay c5 (by decide +kernel) (by decide +kernel))))
                        (Reserve.pay c7 (by decide +kernel) (by decide +kernel))))
                    (Reserve.pay c7 (by decide +kernel) (by decide +kernel)))
                  (Reserve.byW (x₀ := 90)
                    (Reserve.byD (x₀ := 297)
                      (Reserve.byW (x₀ := 89)
                        (Reserve.byW (x₀ := 88)
                          (Reserve.pay c6 (by decide +kernel) (by decide +kernel))
                          (Reserve.byD (x₀ := 292)
                            (Reserve.pay c6 (by decide +kernel) (by decide +kernel))
                            (Reserve.pay c6 (by decide +kernel) (by decide +kernel))))
                        (Reserve.pay c7 (by decide +kernel) (by decide +kernel)))
                      (Reserve.byW (x₀ := 89)
                        (Reserve.pay c6 (by decide +kernel) (by decide +kernel))
                        (Reserve.pay c7 (by decide +kernel) (by decide +kernel))))
                    (Reserve.pay c7 (by decide +kernel) (by decide +kernel))))
                (Reserve.pay c7 (by decide +kernel) (by decide +kernel))))))))
theorem paid : Plane W0 v 0 0 29 177 57 :=
  BillBox.done ⟨5,233355402936000000,⟨_,_,c0,std,boxes⟩,by decide +kernel⟩
end Route1
end Bank876

end Koala7049
