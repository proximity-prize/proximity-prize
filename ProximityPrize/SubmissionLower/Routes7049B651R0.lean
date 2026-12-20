import ProximityPrize.SubmissionLower.Window7049B651

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 28000
namespace Koala7049
open Koala7000.Plucker.Sliced
open Koala7000.MiddleBanks
open Koala7014.ReverseCheck Koala7014.Bezout4Cap Koala7014.CascadePair.Surface
open Koala7039 Koala7049.Facts
namespace Bank651
namespace Route0
def v : Class4 := ((0,0,0,0),0)
def W := fitWindow W0 0 0 6
def D := rowSet W v
def b := zone W.hi v
def t1 : Pass := ⟨⟨⟨217,295,95,95,44,74,224⟩,23⟩,[⟨⟨185,252,81,81,37,73,221⟩,11⟩, ⟨⟨180,245,79,79,36,73,221⟩,9⟩],[⟨⟨220,299,96,96,45,74,224⟩,24⟩],6⟩
def t2 : Pass := ⟨⟨⟨171,233,75,75,35,31,223⟩,25⟩,[⟨⟨159,216,70,70,33,31,222⟩,17⟩, ⟨⟨155,211,67,67,31,31,222⟩,14⟩],[⟨⟨220,299,96,96,44,35,251⟩,58⟩],10⟩
def t3 : Pass := ⟨⟨⟨165,225,72,72,33,22,252⟩,32⟩,[⟨⟨151,206,66,66,31,20,230⟩,21⟩, ⟨⟨146,198,64,64,30,19,219⟩,17⟩],[⟨⟨221,300,97,97,45,22,252⟩,77⟩],12⟩
def t4 : Pass := ⟨⟨⟨160,218,69,69,32,18,246⟩,31⟩,[],[⟨⟨220,299,97,97,45,19,256⟩,83⟩],21⟩
private theorem h1 : ∀ x ∈ t1.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe0, (List.forall_mem_cons.mpr ⟨probe1, (List.forall_mem_cons.mpr ⟨probe2, (List.forall_mem_cons.mpr ⟨probe3, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h2 : ∀ x ∈ t2.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe4, (List.forall_mem_cons.mpr ⟨probe5, (List.forall_mem_cons.mpr ⟨probe6, (List.forall_mem_cons.mpr ⟨probe7, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h3 : ∀ x ∈ t3.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe8, (List.forall_mem_cons.mpr ⟨probe9, (List.forall_mem_cons.mpr ⟨probe10, (List.forall_mem_cons.mpr ⟨probe11, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h4 : ∀ x ∈ t4.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe12, (List.forall_mem_cons.mpr ⟨probe13, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)
theorem c4 : Credit W b D 21 0 := .last (by decide +kernel)
private theorem c3 : Credit W b D 12 29477157430000000 := .hop (s := t4) (t := 0) h4 (by decide +kernel) c4
private theorem c2 : Credit W b D 10 39616305377000000 := .hop (s := t3) (t := 29477157430000000) h3 (by decide +kernel) c3
private theorem c1 : Credit W b D 6 67479189369000000 := .hop (s := t2) (t := 39616305377000000) h2 (by decide +kernel) c2
private theorem c0 : Credit W b D 2 147790257640000000 := .hop (s := t1) (t := 67479189369000000) h1 (by decide +kernel) c1
theorem std : Standard W b D 2 147790257640000000 249590966059000000 := by decide +kernel
theorem boxes : Reserve W b D 2 249590966059000000 0 2 D.z.cap.1.1 D.z.cap.1.2.2.2 :=
  Reserve.byW (x₀ := 51)
    (Reserve.byW (x₀ := 26)
      (Reserve.free (by decide +kernel))
      (Reserve.byD (x₀ := 155)
        (Reserve.free (by decide +kernel))
        (Reserve.byW (x₀ := 39)
          (Reserve.pay c0 (by decide +kernel) (by decide +kernel))
          (Reserve.byD (x₀ := 233)
            (Reserve.pay c0 (by decide +kernel) (by decide +kernel))
            (Reserve.pay c1 (by decide +kernel) (by decide +kernel))))))
    (Reserve.byD (x₀ := 155)
      (Reserve.byD (x₀ := 77)
        (Reserve.pay c0 (by decide +kernel) (by decide +kernel))
        (Reserve.byD (x₀ := 116)
          (Reserve.byW (x₀ := 76)
            (Reserve.pay c0 (by decide +kernel) (by decide +kernel))
            (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
          (Reserve.byW (x₀ := 76)
            (Reserve.byW (x₀ := 64)
              (Reserve.free (by decide +kernel))
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
            (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))))
      (Reserve.byW (x₀ := 76)
        (Reserve.byD (x₀ := 233)
          (Reserve.byW (x₀ := 64)
            (Reserve.byD (x₀ := 194)
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
            (Reserve.byD (x₀ := 194)
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))))
          (Reserve.byW (x₀ := 64)
            (Reserve.byW (x₀ := 58)
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
            (Reserve.byW (x₀ := 70)
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
              (Reserve.byD (x₀ := 272)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.byW (x₀ := 73)
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))))))
        (Reserve.byD (x₀ := 233)
          (Reserve.byD (x₀ := 194)
            (Reserve.byW (x₀ := 88)
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
              (Reserve.pay c4 (by decide +kernel) (by decide +kernel)))
            (Reserve.byW (x₀ := 88)
              (Reserve.byW (x₀ := 82)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
              (Reserve.pay c4 (by decide +kernel) (by decide +kernel))))
          (Reserve.byW (x₀ := 88)
            (Reserve.byD (x₀ := 272)
              (Reserve.byW (x₀ := 82)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.byD (x₀ := 253)
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel))))
              (Reserve.byW (x₀ := 82)
                (Reserve.byD (x₀ := 291)
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel)))
                (Reserve.byD (x₀ := 291)
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c3 (by decide +kernel) (by decide +kernel)))))
            (Reserve.pay c4 (by decide +kernel) (by decide +kernel))))))
theorem paid : Plane W0 v 0 0 0 192 40 :=
  BillBox.done ⟨6,249590966059000000,⟨_,_,c0,std,boxes⟩,by decide +kernel⟩
end Route0
namespace Route1
def v : Class4 := ((0,0,0,0),0)
def W := fitWindow W0 0 41 6
def D := rowSet W v
def b := zone W.hi v
def t1 : Pass := ⟨⟨⟨217,295,95,95,44,74,224⟩,23⟩,[⟨⟨185,252,81,81,37,73,221⟩,11⟩, ⟨⟨176,240,76,76,36,73,221⟩,7⟩],[⟨⟨220,299,96,96,45,74,224⟩,24⟩],6⟩
def t2 : Pass := ⟨⟨⟨171,233,75,75,35,31,223⟩,25⟩,[⟨⟨155,211,67,67,31,31,222⟩,14⟩, ⟨⟨149,203,65,65,30,31,223⟩,11⟩],[⟨⟨220,299,96,96,44,35,251⟩,58⟩],10⟩
def t3 : Pass := ⟨⟨⟨165,225,72,72,33,22,252⟩,32⟩,[⟨⟨146,198,64,64,30,19,219⟩,17⟩, ⟨⟨143,195,61,61,29,19,219⟩,14⟩],[⟨⟨221,300,97,97,45,22,252⟩,77⟩],12⟩
def t4 : Pass := ⟨⟨⟨160,218,69,69,32,18,246⟩,31⟩,[⟨⟨153,208,67,67,31,18,246⟩,26⟩],[⟨⟨220,299,97,97,45,19,256⟩,83⟩],21⟩
private theorem h1 : ∀ x ∈ t1.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe0, (List.forall_mem_cons.mpr ⟨probe1, (List.forall_mem_cons.mpr ⟨probe14, (List.forall_mem_cons.mpr ⟨probe3, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h2 : ∀ x ∈ t2.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe4, (List.forall_mem_cons.mpr ⟨probe6, (List.forall_mem_cons.mpr ⟨probe15, (List.forall_mem_cons.mpr ⟨probe7, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h3 : ∀ x ∈ t3.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe8, (List.forall_mem_cons.mpr ⟨probe10, (List.forall_mem_cons.mpr ⟨probe16, (List.forall_mem_cons.mpr ⟨probe11, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h4 : ∀ x ∈ t4.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe12, (List.forall_mem_cons.mpr ⟨probe17, (List.forall_mem_cons.mpr ⟨probe13, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)
theorem c4 : Credit W b D 21 0 := .last (by decide +kernel)
private theorem c3 : Credit W b D 12 28082061406000000 := .hop (s := t4) (t := 0) h4 (by decide +kernel) c4
private theorem c2 : Credit W b D 10 38075349851000000 := .hop (s := t3) (t := 28082061406000000) h3 (by decide +kernel) c3
private theorem c1 : Credit W b D 6 65911115254000000 := .hop (s := t2) (t := 38075349851000000) h2 (by decide +kernel) c2
private theorem c0 : Credit W b D 2 143165525501000000 := .hop (s := t1) (t := 65911115254000000) h1 (by decide +kernel) c1
theorem std : Standard W b D 2 143165525501000000 251856269820000000 := by decide +kernel
theorem boxes : Reserve W b D 2 251856269820000000 0 2 D.z.cap.1.1 D.z.cap.1.2.2.2 :=
  Reserve.byW (x₀ := 51)
    (Reserve.byW (x₀ := 26)
      (Reserve.free (by decide +kernel))
      (Reserve.byD (x₀ := 155)
        (Reserve.free (by decide +kernel))
        (Reserve.byW (x₀ := 39)
          (Reserve.pay c0 (by decide +kernel) (by decide +kernel))
          (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))))
    (Reserve.byD (x₀ := 155)
      (Reserve.byD (x₀ := 77)
        (Reserve.pay c0 (by decide +kernel) (by decide +kernel))
        (Reserve.byD (x₀ := 116)
          (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
          (Reserve.byW (x₀ := 76)
            (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
            (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))))
      (Reserve.byW (x₀ := 76)
        (Reserve.byD (x₀ := 233)
          (Reserve.byW (x₀ := 64)
            (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
            (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
          (Reserve.byW (x₀ := 64)
            (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
            (Reserve.byW (x₀ := 70)
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
              (Reserve.byD (x₀ := 272)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))))))
        (Reserve.byD (x₀ := 233)
          (Reserve.byD (x₀ := 194)
            (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
            (Reserve.byW (x₀ := 88)
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
              (Reserve.pay c4 (by decide +kernel) (by decide +kernel))))
          (Reserve.byW (x₀ := 88)
            (Reserve.byD (x₀ := 272)
              (Reserve.byW (x₀ := 82)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c2 (by decide +kernel) (by decide +kernel)))
              (Reserve.byW (x₀ := 82)
                (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c3 (by decide +kernel) (by decide +kernel))))
            (Reserve.pay c4 (by decide +kernel) (by decide +kernel))))))
theorem paid : Plane W0 v 0 0 41 96 62 :=
  BillBox.done ⟨6,251856269820000000,⟨_,_,c0,std,boxes⟩,by decide +kernel⟩
end Route1
namespace Route2
def v : Class4 := ((0,0,0,0),0)
def W := fitWindow W0 97 41 7
def D := rowSet W v
def b := zone W.hi v
def t1 : Pass := ⟨⟨⟨217,295,95,95,44,74,224⟩,23⟩,[⟨⟨193,263,84,84,39,73,221⟩,14⟩, ⟨⟨176,240,76,76,36,73,221⟩,7⟩],[⟨⟨220,299,96,96,45,74,224⟩,24⟩],6⟩
def t2 : Pass := ⟨⟨⟨171,233,75,75,35,31,223⟩,25⟩,[⟨⟨155,211,67,67,31,31,222⟩,14⟩, ⟨⟨149,203,65,65,30,31,223⟩,11⟩],[⟨⟨220,299,96,96,44,35,251⟩,58⟩],10⟩
def t3 : Pass := ⟨⟨⟨165,225,72,72,33,22,252⟩,32⟩,[⟨⟨151,206,66,66,31,20,230⟩,21⟩, ⟨⟨143,195,61,61,29,19,219⟩,14⟩],[⟨⟨221,300,97,97,45,22,252⟩,77⟩],12⟩
def t4 : Pass := ⟨⟨⟨160,218,69,69,32,18,246⟩,31⟩,[⟨⟨153,208,67,67,31,18,246⟩,26⟩],[⟨⟨220,299,97,97,45,19,256⟩,83⟩],21⟩
private theorem h1 : ∀ x ∈ t1.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe0, (List.forall_mem_cons.mpr ⟨probe18, (List.forall_mem_cons.mpr ⟨probe14, (List.forall_mem_cons.mpr ⟨probe3, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h2 : ∀ x ∈ t2.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe4, (List.forall_mem_cons.mpr ⟨probe6, (List.forall_mem_cons.mpr ⟨probe15, (List.forall_mem_cons.mpr ⟨probe7, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h3 : ∀ x ∈ t3.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe8, (List.forall_mem_cons.mpr ⟨probe9, (List.forall_mem_cons.mpr ⟨probe16, (List.forall_mem_cons.mpr ⟨probe11, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h4 : ∀ x ∈ t4.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe12, (List.forall_mem_cons.mpr ⟨probe17, (List.forall_mem_cons.mpr ⟨probe13, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)
theorem c4 : Credit W b D 21 0 := .last (by decide +kernel)
private theorem c3 : Credit W b D 12 27403428859000000 := .hop (s := t4) (t := 0) h4 (by decide +kernel) c4
private theorem c2 : Credit W b D 10 36884613404000000 := .hop (s := t3) (t := 27403428859000000) h3 (by decide +kernel) c3
private theorem c1 : Credit W b D 6 62947888794000000 := .hop (s := t2) (t := 36884613404000000) h2 (by decide +kernel) c2
private theorem c0 : Credit W b D 2 139383032185000000 := .hop (s := t1) (t := 62947888794000000) h1 (by decide +kernel) c1
theorem std : Standard W b D 2 139383032185000000 222649673732000000 := by decide +kernel
theorem boxes : Reserve W b D 2 222649673732000000 0 2 D.z.cap.1.1 D.z.cap.1.2.2.2 :=
  Reserve.byW (x₀ := 51)
    (Reserve.byW (x₀ := 26)
      (Reserve.free (by decide +kernel))
      (Reserve.byD (x₀ := 155)
        (Reserve.free (by decide +kernel))
        (Reserve.byW (x₀ := 39)
          (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
          (Reserve.byD (x₀ := 233)
            (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
            (Reserve.pay c1 (by decide +kernel) (by decide +kernel))))))
    (Reserve.byD (x₀ := 155)
      (Reserve.byD (x₀ := 77)
        (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
        (Reserve.byD (x₀ := 116)
          (Reserve.byW (x₀ := 76)
            (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
            (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
          (Reserve.byW (x₀ := 76)
            (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
            (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))))
      (Reserve.byW (x₀ := 76)
        (Reserve.byD (x₀ := 233)
          (Reserve.byW (x₀ := 64)
            (Reserve.byD (x₀ := 194)
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
            (Reserve.byD (x₀ := 194)
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))))
          (Reserve.byW (x₀ := 64)
            (Reserve.byW (x₀ := 58)
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
            (Reserve.byW (x₀ := 70)
              (Reserve.byD (x₀ := 272)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
              (Reserve.byD (x₀ := 272)
                (Reserve.byD (x₀ := 253)
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
                (Reserve.byW (x₀ := 73)
                  (Reserve.byD (x₀ := 291)
                    (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                    (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel)))))))
        (Reserve.byD (x₀ := 233)
          (Reserve.byD (x₀ := 194)
            (Reserve.byW (x₀ := 88)
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
              (Reserve.pay c4 (by decide +kernel) (by decide +kernel)))
            (Reserve.byW (x₀ := 88)
              (Reserve.byW (x₀ := 82)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.byD (x₀ := 214)
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel))))
              (Reserve.pay c4 (by decide +kernel) (by decide +kernel))))
          (Reserve.byW (x₀ := 88)
            (Reserve.byD (x₀ := 272)
              (Reserve.byW (x₀ := 82)
                (Reserve.byD (x₀ := 253)
                  (Reserve.byW (x₀ := 79)
                    (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                    (Reserve.pay c2 (by decide +kernel) (by decide +kernel)))
                  (Reserve.byW (x₀ := 79)
                    (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                    (Reserve.pay c2 (by decide +kernel) (by decide +kernel))))
                (Reserve.byD (x₀ := 253)
                  (Reserve.byW (x₀ := 85)
                    (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                    (Reserve.byD (x₀ := 243)
                      (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                      (Reserve.byD (x₀ := 248)
                        (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                        (Reserve.pay c2 (by decide +kernel) (by decide +kernel)))))
                  (Reserve.byW (x₀ := 85)
                    (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                    (Reserve.byD (x₀ := 263)
                      (Reserve.byD (x₀ := 258)
                        (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                        (Reserve.byW (x₀ := 87)
                          (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                          (Reserve.pay c4 (by decide +kernel) (by decide +kernel))))
                      (Reserve.byW (x₀ := 87)
                        (Reserve.byW (x₀ := 86)
                          (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                          (Reserve.pay c4 (by decide +kernel) (by decide +kernel)))
                        (Reserve.pay c4 (by decide +kernel) (by decide +kernel)))))))
              (Reserve.byW (x₀ := 82)
                (Reserve.byD (x₀ := 291)
                  (Reserve.byW (x₀ := 79)
                    (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                    (Reserve.pay c3 (by decide +kernel) (by decide +kernel)))
                  (Reserve.byW (x₀ := 79)
                    (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                    (Reserve.pay c3 (by decide +kernel) (by decide +kernel))))
                (Reserve.byD (x₀ := 291)
                  (Reserve.byW (x₀ := 85)
                    (Reserve.byD (x₀ := 282)
                      (Reserve.pay c3 (by decide +kernel) (by decide +kernel))
                      (Reserve.pay c3 (by decide +kernel) (by decide +kernel)))
                    (Reserve.byD (x₀ := 282)
                      (Reserve.byD (x₀ := 277)
                        (Reserve.byW (x₀ := 87)
                          (Reserve.pay c3 (by decide +kernel) (by decide +kernel))
                          (Reserve.pay c4 (by decide +kernel) (by decide +kernel)))
                        (Reserve.byW (x₀ := 87)
                          (Reserve.pay c3 (by decide +kernel) (by decide +kernel))
                          (Reserve.pay c4 (by decide +kernel) (by decide +kernel))))
                      (Reserve.byW (x₀ := 87)
                        (Reserve.byW (x₀ := 86)
                          (Reserve.pay c3 (by decide +kernel) (by decide +kernel))
                          (Reserve.pay c4 (by decide +kernel) (by decide +kernel)))
                        (Reserve.pay c4 (by decide +kernel) (by decide +kernel)))))
                  (Reserve.byW (x₀ := 85)
                    (Reserve.byD (x₀ := 301)
                      (Reserve.pay c3 (by decide +kernel) (by decide +kernel))
                      (Reserve.pay c3 (by decide +kernel) (by decide +kernel)))
                    (Reserve.byD (x₀ := 301)
                      (Reserve.byW (x₀ := 87)
                        (Reserve.byW (x₀ := 86)
                          (Reserve.pay c3 (by decide +kernel) (by decide +kernel))
                          (Reserve.pay c4 (by decide +kernel) (by decide +kernel)))
                        (Reserve.pay c4 (by decide +kernel) (by decide +kernel)))
                      (Reserve.byW (x₀ := 87)
                        (Reserve.byW (x₀ := 86)
                          (Reserve.byD (x₀ := 306)
                            (Reserve.pay c3 (by decide +kernel) (by decide +kernel))
                            (Reserve.pay c4 (by decide +kernel) (by decide +kernel)))
                          (Reserve.pay c4 (by decide +kernel) (by decide +kernel)))
                        (Reserve.pay c4 (by decide +kernel) (by decide +kernel))))))))
            (Reserve.pay c4 (by decide +kernel) (by decide +kernel))))))
theorem paid : Plane W0 v 0 97 41 192 62 :=
  BillBox.done ⟨7,222649673732000000,⟨_,_,c0,std,boxes⟩,by decide +kernel⟩
end Route2
end Bank651

end Koala7049
