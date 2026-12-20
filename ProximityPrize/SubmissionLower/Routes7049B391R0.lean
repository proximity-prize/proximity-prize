import ProximityPrize.SubmissionLower.Window7049B391

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 28000
namespace Koala7049
open Koala7000.Plucker.Sliced
open Koala7000.MiddleBanks
open Koala7014.ReverseCheck Koala7014.Bezout4Cap Koala7014.CascadePair.Surface
open Koala7039 Koala7049.Facts
namespace Bank391
namespace Route0
def v : Class4 := ((0,0,0,0),0)
def W := fitWindow W0 0 0 6
def D := rowSet W v
def b := zone W.hi v
def t1 : Pass := ⟨⟨⟨205,279,90,90,42,57,229⟩,32⟩,[],[⟨⟨221,300,97,97,45,57,231⟩,45⟩],22⟩
private theorem h1 : ∀ x ∈ t1.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe0, (List.forall_mem_cons.mpr ⟨probe1, (by simp)⟩)⟩)
theorem c1 : Credit W b D 22 0 := .last (by decide +kernel)
private theorem c0 : Credit W b D 3 127875408812000000 := .hop (s := t1) (t := 0) h1 (by decide +kernel) c1
theorem std : Standard W b D 3 127875408812000000 243344880239000000 := by decide +kernel
theorem boxes : Reserve W b D 3 243344880239000000 0 2 D.z.cap.1.1 D.z.cap.1.2.2.2 :=
  Reserve.byW (x₀ := 49)
    (Reserve.byW (x₀ := 25)
      (Reserve.free (by decide +kernel))
      (Reserve.byD (x₀ := 149)
        (Reserve.free (by decide +kernel))
        (Reserve.pay c0 (by decide +kernel) (by decide +kernel))))
    (Reserve.byD (x₀ := 149)
      (Reserve.byD (x₀ := 74)
        (Reserve.pay c0 (by decide +kernel) (by decide +kernel))
        (Reserve.byD (x₀ := 112)
          (Reserve.pay c0 (by decide +kernel) (by decide +kernel))
          (Reserve.byW (x₀ := 73)
            (Reserve.pay c0 (by decide +kernel) (by decide +kernel))
            (Reserve.pay c0 (by decide +kernel) (by decide +kernel)))))
      (Reserve.byW (x₀ := 73)
        (Reserve.byD (x₀ := 224)
          (Reserve.byW (x₀ := 61)
            (Reserve.pay c0 (by decide +kernel) (by decide +kernel))
            (Reserve.pay c0 (by decide +kernel) (by decide +kernel)))
          (Reserve.byW (x₀ := 61)
            (Reserve.pay c0 (by decide +kernel) (by decide +kernel))
            (Reserve.byW (x₀ := 67)
              (Reserve.byD (x₀ := 262)
                (Reserve.pay c0 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
              (Reserve.byD (x₀ := 262)
                (Reserve.byD (x₀ := 243)
                  (Reserve.pay c0 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))))))
        (Reserve.byD (x₀ := 224)
          (Reserve.byD (x₀ := 187)
            (Reserve.byW (x₀ := 85)
              (Reserve.pay c0 (by decide +kernel) (by decide +kernel))
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
            (Reserve.byW (x₀ := 85)
              (Reserve.byW (x₀ := 79)
                (Reserve.byD (x₀ := 206)
                  (Reserve.pay c0 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c0 (by decide +kernel) (by decide +kernel)))
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))))
          (Reserve.byW (x₀ := 85)
            (Reserve.byD (x₀ := 262)
              (Reserve.byW (x₀ := 79)
                (Reserve.byD (x₀ := 243)
                  (Reserve.byW (x₀ := 76)
                    (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                    (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
              (Reserve.byW (x₀ := 79)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))))
            (Reserve.pay c1 (by decide +kernel) (by decide +kernel))))))
theorem paid : Plane W0 v 0 0 0 214 43 :=
  BillBox.done ⟨6,243344880239000000,⟨_,_,c0,std,boxes⟩,by decide +kernel⟩
end Route0
namespace Route1
def v : Class4 := ((0,0,0,0),0)
def W := fitWindow W0 0 44 6
def D := rowSet W v
def b := zone W.hi v
def t1 : Pass := ⟨⟨⟨205,279,90,90,42,57,229⟩,32⟩,[⟨⟨199,271,86,86,40,58,235⟩,26⟩],[⟨⟨221,300,97,97,45,57,231⟩,45⟩],22⟩
private theorem h1 : ∀ x ∈ t1.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe0, (List.forall_mem_cons.mpr ⟨probe2, (List.forall_mem_cons.mpr ⟨probe1, (by simp)⟩)⟩)⟩)
theorem c1 : Credit W b D 22 0 := .last (by decide +kernel)
private theorem c0 : Credit W b D 3 124262086566000000 := .hop (s := t1) (t := 0) h1 (by decide +kernel) c1
theorem std : Standard W b D 3 124262086566000000 237435235995000000 := by decide +kernel
theorem boxes : Reserve W b D 3 237435235995000000 0 2 D.z.cap.1.1 D.z.cap.1.2.2.2 :=
  Reserve.byW (x₀ := 49)
    (Reserve.byW (x₀ := 25)
      (Reserve.free (by decide +kernel))
      (Reserve.byD (x₀ := 149)
        (Reserve.free (by decide +kernel))
        (Reserve.pay c0 (by decide +kernel) (by decide +kernel))))
    (Reserve.byD (x₀ := 149)
      (Reserve.byD (x₀ := 74)
        (Reserve.pay c0 (by decide +kernel) (by decide +kernel))
        (Reserve.byD (x₀ := 112)
          (Reserve.pay c0 (by decide +kernel) (by decide +kernel))
          (Reserve.pay c0 (by decide +kernel) (by decide +kernel))))
      (Reserve.byW (x₀ := 73)
        (Reserve.byD (x₀ := 224)
          (Reserve.byW (x₀ := 61)
            (Reserve.pay c0 (by decide +kernel) (by decide +kernel))
            (Reserve.pay c0 (by decide +kernel) (by decide +kernel)))
          (Reserve.byW (x₀ := 61)
            (Reserve.pay c0 (by decide +kernel) (by decide +kernel))
            (Reserve.byW (x₀ := 67)
              (Reserve.byD (x₀ := 262)
                (Reserve.pay c0 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
              (Reserve.byD (x₀ := 262)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))))))
        (Reserve.byD (x₀ := 224)
          (Reserve.byD (x₀ := 187)
            (Reserve.byW (x₀ := 85)
              (Reserve.pay c0 (by decide +kernel) (by decide +kernel))
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
            (Reserve.byW (x₀ := 85)
              (Reserve.byW (x₀ := 79)
                (Reserve.pay c0 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))))
          (Reserve.byW (x₀ := 85)
            (Reserve.byD (x₀ := 262)
              (Reserve.byW (x₀ := 79)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
              (Reserve.byW (x₀ := 79)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))))
            (Reserve.pay c1 (by decide +kernel) (by decide +kernel))))))
theorem paid : Plane W0 v 0 0 44 126 69 :=
  BillBox.done ⟨6,237435235995000000,⟨_,_,c0,std,boxes⟩,by decide +kernel⟩
end Route1
namespace Route2
def v : Class4 := ((0,0,0,0),0)
def W := fitWindow W0 127 44 7
def D := rowSet W v
def b := zone W.hi v
def t1 : Pass := ⟨⟨⟨205,279,90,90,42,57,229⟩,32⟩,[⟨⟨199,271,86,86,40,58,235⟩,26⟩],[⟨⟨221,300,97,97,45,57,231⟩,45⟩],22⟩
private theorem h1 : ∀ x ∈ t1.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe0, (List.forall_mem_cons.mpr ⟨probe2, (List.forall_mem_cons.mpr ⟨probe1, (by simp)⟩)⟩)⟩)
theorem c1 : Credit W b D 22 0 := .last (by decide +kernel)
private theorem c0 : Credit W b D 3 118257518098000000 := .hop (s := t1) (t := 0) h1 (by decide +kernel) c1
theorem std : Standard W b D 3 118257518098000000 226985418570000000 := by decide +kernel
theorem boxes : Reserve W b D 3 226985418570000000 0 2 D.z.cap.1.1 D.z.cap.1.2.2.2 :=
  Reserve.byW (x₀ := 49)
    (Reserve.byW (x₀ := 25)
      (Reserve.free (by decide +kernel))
      (Reserve.byD (x₀ := 149)
        (Reserve.free (by decide +kernel))
        (Reserve.pay c0 (by decide +kernel) (by decide +kernel))))
    (Reserve.byD (x₀ := 149)
      (Reserve.byD (x₀ := 74)
        (Reserve.pay c0 (by decide +kernel) (by decide +kernel))
        (Reserve.byD (x₀ := 112)
          (Reserve.pay c0 (by decide +kernel) (by decide +kernel))
          (Reserve.byW (x₀ := 73)
            (Reserve.pay c0 (by decide +kernel) (by decide +kernel))
            (Reserve.pay c0 (by decide +kernel) (by decide +kernel)))))
      (Reserve.byW (x₀ := 73)
        (Reserve.byD (x₀ := 224)
          (Reserve.byW (x₀ := 61)
            (Reserve.pay c0 (by decide +kernel) (by decide +kernel))
            (Reserve.pay c0 (by decide +kernel) (by decide +kernel)))
          (Reserve.byW (x₀ := 61)
            (Reserve.pay c0 (by decide +kernel) (by decide +kernel))
            (Reserve.byW (x₀ := 67)
              (Reserve.byD (x₀ := 262)
                (Reserve.pay c0 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
              (Reserve.byD (x₀ := 262)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))))))
        (Reserve.byD (x₀ := 224)
          (Reserve.byD (x₀ := 187)
            (Reserve.byW (x₀ := 85)
              (Reserve.pay c0 (by decide +kernel) (by decide +kernel))
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
            (Reserve.byW (x₀ := 85)
              (Reserve.byW (x₀ := 79)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))))
          (Reserve.byW (x₀ := 85)
            (Reserve.byD (x₀ := 262)
              (Reserve.byW (x₀ := 79)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
              (Reserve.byW (x₀ := 79)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))))
            (Reserve.pay c1 (by decide +kernel) (by decide +kernel))))))
theorem paid : Plane W0 v 0 127 44 214 55 :=
  BillBox.done ⟨7,226985418570000000,⟨_,_,c0,std,boxes⟩,by decide +kernel⟩
end Route2
namespace Route3
def v : Class4 := ((0,0,0,0),0)
def W := fitWindow W0 127 56 7
def D := rowSet W v
def b := zone W.hi v
def t1 : Pass := ⟨⟨⟨205,279,90,90,42,57,229⟩,32⟩,[⟨⟨199,271,86,86,40,58,235⟩,26⟩],[⟨⟨221,300,97,97,45,57,231⟩,45⟩],22⟩
private theorem h1 : ∀ x ∈ t1.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe0, (List.forall_mem_cons.mpr ⟨probe2, (List.forall_mem_cons.mpr ⟨probe1, (by simp)⟩)⟩)⟩)
theorem c1 : Credit W b D 22 0 := .last (by decide +kernel)
private theorem c0 : Credit W b D 3 118257383821000000 := .hop (s := t1) (t := 0) h1 (by decide +kernel) c1
theorem std : Standard W b D 3 118257383821000000 224728421145000000 := by decide +kernel
theorem boxes : Reserve W b D 3 224728421145000000 0 2 D.z.cap.1.1 D.z.cap.1.2.2.2 :=
  Reserve.byW (x₀ := 49)
    (Reserve.byW (x₀ := 25)
      (Reserve.free (by decide +kernel))
      (Reserve.byD (x₀ := 149)
        (Reserve.free (by decide +kernel))
        (Reserve.pay c0 (by decide +kernel) (by decide +kernel))))
    (Reserve.byD (x₀ := 149)
      (Reserve.byD (x₀ := 74)
        (Reserve.pay c0 (by decide +kernel) (by decide +kernel))
        (Reserve.byD (x₀ := 112)
          (Reserve.pay c0 (by decide +kernel) (by decide +kernel))
          (Reserve.byW (x₀ := 73)
            (Reserve.pay c0 (by decide +kernel) (by decide +kernel))
            (Reserve.pay c0 (by decide +kernel) (by decide +kernel)))))
      (Reserve.byW (x₀ := 73)
        (Reserve.byD (x₀ := 224)
          (Reserve.byW (x₀ := 61)
            (Reserve.pay c0 (by decide +kernel) (by decide +kernel))
            (Reserve.pay c0 (by decide +kernel) (by decide +kernel)))
          (Reserve.byW (x₀ := 61)
            (Reserve.pay c0 (by decide +kernel) (by decide +kernel))
            (Reserve.byW (x₀ := 67)
              (Reserve.byD (x₀ := 262)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))))
        (Reserve.byD (x₀ := 224)
          (Reserve.byD (x₀ := 187)
            (Reserve.byW (x₀ := 85)
              (Reserve.pay c0 (by decide +kernel) (by decide +kernel))
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
            (Reserve.byW (x₀ := 85)
              (Reserve.byW (x₀ := 79)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))))
          (Reserve.byW (x₀ := 85)
            (Reserve.byD (x₀ := 262)
              (Reserve.byW (x₀ := 79)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
              (Reserve.byW (x₀ := 79)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))))
            (Reserve.pay c1 (by decide +kernel) (by decide +kernel))))))
theorem paid : Plane W0 v 0 127 56 160 69 :=
  BillBox.done ⟨7,224728421145000000,⟨_,_,c0,std,boxes⟩,by decide +kernel⟩
end Route3
end Bank391

end Koala7049
