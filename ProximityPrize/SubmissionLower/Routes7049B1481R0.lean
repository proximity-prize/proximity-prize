import ProximityPrize.SubmissionLower.Window7049B1481

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 28000
namespace Koala7049
open Koala7000.Plucker.Sliced
open Koala7000.MiddleBanks
open Koala7014.ReverseCheck Koala7014.Bezout4Cap Koala7014.CascadePair.Surface
open Koala7039 Koala7049.Facts
namespace Bank1481
namespace Route0
def v : Class4 := ((0,0,0,0),0)
def W := fitWindow W0 0 0 5
def D := rowSet W v
def b := zone W.hi v
def t1 : Pass := ⟨⟨⟨185,252,81,81,38,84,169⟩,5⟩,[⟨⟨170,231,75,75,35,84,169⟩,3⟩, ⟨⟨163,222,71,71,33,84,169⟩,2⟩],[⟨⟨185,252,81,81,38,84,169⟩,5⟩],2⟩
def t2 : Pass := ⟨⟨⟨187,255,82,82,38,60,182⟩,13⟩,[⟨⟨158,215,69,69,32,56,170⟩,7⟩, ⟨⟨143,195,62,62,29,56,170⟩,4⟩],[⟨⟨187,255,82,82,38,60,182⟩,13⟩],3⟩
def t3 : Pass := ⟨⟨⟨173,236,75,75,34,49,199⟩,16⟩,[⟨⟨146,199,63,63,30,42,171⟩,9⟩, ⟨⟨130,177,56,56,26,42,170⟩,5⟩],[⟨⟨190,259,83,83,38,49,199⟩,21⟩],4⟩
def t4 : Pass := ⟨⟨⟨168,229,73,73,33,38,194⟩,20⟩,[⟨⟨140,191,60,60,28,33,169⟩,11⟩, ⟨⟨126,172,54,54,24,33,169⟩,7⟩],[⟨⟨188,256,82,82,37,44,224⟩,27⟩],5⟩
def t5 : Pass := ⟨⟨⟨169,230,73,73,34,33,203⟩,25⟩,[⟨⟨139,189,60,60,28,27,167⟩,14⟩, ⟨⟨124,169,53,53,24,27,167⟩,9⟩],[⟨⟨190,259,83,83,39,39,239⟩,34⟩],6⟩
def t6 : Pass := ⟨⟨⟨142,194,61,61,28,25,181⟩,18⟩,[⟨⟨123,167,53,53,25,23,167⟩,11⟩, ⟨⟨119,162,50,50,23,25,181⟩,9⟩],[⟨⟨190,258,83,83,39,34,244⟩,39⟩],7⟩
def t7 : Pass := ⟨⟨⟨138,188,59,59,28,23,191⟩,19⟩,[⟨⟨126,171,54,54,25,21,175⟩,14⟩, ⟨⟨120,164,50,50,23,20,167⟩,11⟩],[⟨⟨190,259,83,83,39,31,255⟩,44⟩],9⟩
def t8 : Pass := ⟨⟨⟨128,175,55,55,25,18,189⟩,19⟩,[⟨⟨124,169,53,53,24,18,189⟩,17⟩, ⟨⟨117,160,50,50,24,17,179⟩,14⟩],[⟨⟨190,259,82,82,38,24,249⟩,51⟩],12⟩
def t9 : Pass := ⟨⟨⟨127,173,54,54,25,16,220⟩,23⟩,[⟨⟨122,166,53,53,25,14,194⟩,21⟩, ⟨⟨115,157,49,49,23,13,181⟩,17⟩],[⟨⟨189,257,82,82,38,18,246⟩,59⟩],14⟩
def t10 : Pass := ⟨⟨⟨123,168,53,53,24,12,194⟩,24⟩,[⟨⟨120,164,50,50,23,13,209⟩,21⟩],[],17⟩
def t11 : Pass := ⟨⟨⟨114,156,48,48,21,10,197⟩,21⟩,[],[],20⟩
def t12 : Pass := ⟨⟨⟨116,158,49,49,22,9,209⟩,25⟩,[],[],23⟩
def t13 : Pass := ⟨⟨⟨115,157,49,49,22,8,215⟩,27⟩,[],[],27⟩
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
  (List.forall_mem_cons.mpr ⟨probe22, (List.forall_mem_cons.mpr ⟨probe23, (List.forall_mem_cons.mpr ⟨probe24, (List.forall_mem_cons.mpr ⟨probe25, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h8 : ∀ x ∈ t8.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe26, (List.forall_mem_cons.mpr ⟨probe27, (List.forall_mem_cons.mpr ⟨probe28, (List.forall_mem_cons.mpr ⟨probe29, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h9 : ∀ x ∈ t9.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe30, (List.forall_mem_cons.mpr ⟨probe31, (List.forall_mem_cons.mpr ⟨probe32, (List.forall_mem_cons.mpr ⟨probe33, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h10 : ∀ x ∈ t10.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe34, (List.forall_mem_cons.mpr ⟨probe35, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)
private theorem h11 : ∀ x ∈ t11.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe36, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h12 : ∀ x ∈ t12.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe37, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h13 : ∀ x ∈ t13.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe38, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
theorem c13 : Credit W b D 27 0 := .last (by decide +kernel)
private theorem c12 : Credit W b D 23 4564042813000000 := .hop (s := t13) (t := 0) h13 (by decide +kernel) c13
private theorem c11 : Credit W b D 20 8292643805000000 := .hop (s := t12) (t := 4564042813000000) h12 (by decide +kernel) c12
private theorem c10 : Credit W b D 17 12510452967000000 := .hop (s := t11) (t := 8292643805000000) h11 (by decide +kernel) c11
private theorem c9 : Credit W b D 14 17727923107000000 := .hop (s := t10) (t := 12510452967000000) h10 (by decide +kernel) c10
private theorem c8 : Credit W b D 12 22064235204000000 := .hop (s := t9) (t := 17727923107000000) h9 (by decide +kernel) c9
private theorem c7 : Credit W b D 9 30017636199000000 := .hop (s := t8) (t := 22064235204000000) h8 (by decide +kernel) c8
private theorem c6 : Credit W b D 7 37421257035000000 := .hop (s := t7) (t := 30017636199000000) h7 (by decide +kernel) c7
private theorem c5 : Credit W b D 6 42190658161000000 := .hop (s := t6) (t := 37421257035000000) h6 (by decide +kernel) c6
private theorem c4 : Credit W b D 5 49808569300000000 := .hop (s := t5) (t := 42190658161000000) h5 (by decide +kernel) c5
private theorem c3 : Credit W b D 4 59272854397000000 := .hop (s := t4) (t := 49808569300000000) h4 (by decide +kernel) c4
private theorem c2 : Credit W b D 3 71976119243000000 := .hop (s := t3) (t := 59272854397000000) h3 (by decide +kernel) c3
private theorem c1 : Credit W b D 2 93960092868000000 := .hop (s := t2) (t := 71976119243000000) h2 (by decide +kernel) c2
private theorem c0 : Credit W b D 1 136348864672000000 := .hop (s := t1) (t := 93960092868000000) h1 (by decide +kernel) c1
theorem std : Standard W b D 1 136348864672000000 258798112206000000 := by decide +kernel
theorem boxes : Reserve W b D 1 258798112206000000 0 2 D.z.cap.1.1 D.z.cap.1.2.2.2 :=
  Reserve.byW (x₀ := 49)
    (Reserve.byW (x₀ := 25)
      (Reserve.free (by decide +kernel))
      (Reserve.byD (x₀ := 147)
        (Reserve.free (by decide +kernel))
        (Reserve.pay c0 (by decide +kernel) (by decide +kernel))))
    (Reserve.byD (x₀ := 147)
      (Reserve.byD (x₀ := 73)
        (Reserve.pay c0 (by decide +kernel) (by decide +kernel))
        (Reserve.byD (x₀ := 110)
          (Reserve.pay c0 (by decide +kernel) (by decide +kernel))
          (Reserve.pay c1 (by decide +kernel) (by decide +kernel))))
      (Reserve.byW (x₀ := 73)
        (Reserve.byD (x₀ := 221)
          (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
          (Reserve.byW (x₀ := 61)
            (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
            (Reserve.byW (x₀ := 67)
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
              (Reserve.pay c2 (by decide +kernel) (by decide +kernel)))))
        (Reserve.byD (x₀ := 221)
          (Reserve.byD (x₀ := 184)
            (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
            (Reserve.byW (x₀ := 85)
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
              (Reserve.pay c2 (by decide +kernel) (by decide +kernel))))
          (Reserve.byW (x₀ := 85)
            (Reserve.byD (x₀ := 258)
              (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
              (Reserve.byW (x₀ := 79)
                (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c3 (by decide +kernel) (by decide +kernel))))
            (Reserve.byD (x₀ := 258)
              (Reserve.byW (x₀ := 91)
                (Reserve.pay c3 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c13 (by decide +kernel) (by decide +kernel)))
              (Reserve.byW (x₀ := 91)
                (Reserve.byD (x₀ := 277)
                  (Reserve.pay c4 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c5 (by decide +kernel) (by decide +kernel)))
                (Reserve.pay c13 (by decide +kernel) (by decide +kernel))))))))
theorem paid : Plane W0 v 0 0 0 124 39 :=
  BillBox.done ⟨5,258798112206000000,⟨_,_,c0,std,boxes⟩,by decide +kernel⟩
end Route0
end Bank1481

end Koala7049
