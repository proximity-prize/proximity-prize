import ProximityPrize.SubmissionLower.Window7049B3281

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 28000
namespace Koala7049
open Koala7000.Plucker.Sliced
open Koala7000.MiddleBanks
open Koala7014.ReverseCheck Koala7014.Bezout4Cap Koala7014.CascadePair.Surface
open Koala7039 Koala7049.Facts
namespace Bank3281
namespace Route2
def v : Class4 := ((5,0,1,3),0)
def W := fitWindow W0 0 0 6
def D := rowSet W v
def b := zone W.hi v
def t1 : Pass := ⟨⟨⟨195,265,85,85,39,93,187⟩,6⟩,[⟨⟨155,211,67,67,32,72,145⟩,3⟩, ⟨⟨141,192,61,61,28,65,131⟩,2⟩],[⟨⟨194,264,85,85,40,87,175⟩,6⟩],2⟩
def t2 : Pass := ⟨⟨⟨193,263,84,84,38,64,194⟩,14⟩,[⟨⟨141,192,60,60,28,47,143⟩,7⟩, ⟨⟨115,156,50,50,23,37,113⟩,4⟩],[⟨⟨193,263,84,84,38,64,194⟩,14⟩],3⟩
def t3 : Pass := ⟨⟨⟨186,254,79,79,35,51,207⟩,20⟩,[⟨⟨153,209,65,65,30,42,171⟩,14⟩, ⟨⟨112,153,48,48,22,30,123⟩,7⟩],[⟨⟨195,266,84,84,38,53,215⟩,22⟩],4⟩
def t4 : Pass := ⟨⟨⟨158,215,67,67,30,36,184⟩,20⟩,[⟨⟨117,159,50,50,23,26,134⟩,11⟩, ⟨⟨98,134,41,41,19,23,119⟩,7⟩],[⟨⟨195,266,84,84,38,46,234⟩,29⟩],5⟩
def t5 : Pass := ⟨⟨⟨183,250,75,75,28,39,239⟩,28⟩,[⟨⟨130,178,54,54,25,27,167⟩,17⟩, ⟨⟨97,132,41,41,18,20,125⟩,9⟩],[],6⟩
def t6 : Pass := ⟨⟨⟨112,153,47,47,20,20,146⟩,15⟩,[⟨⟨97,132,41,41,19,17,125⟩,11⟩, ⟨⟨91,125,37,37,17,17,125⟩,9⟩],[⟨⟨193,264,82,82,37,35,251⟩,40⟩],8⟩
def t7 : Pass := ⟨⟨⟨112,153,45,45,18,18,170⟩,18⟩,[⟨⟨96,131,40,40,18,15,143⟩,14⟩, ⟨⟨86,118,36,36,17,13,125⟩,11⟩],[],10⟩
def t8 : Pass := ⟨⟨⟨93,127,38,38,15,12,142⟩,15⟩,[],[],13⟩
def t9 : Pass := ⟨⟨⟨80,109,32,32,13,8,125⟩,13⟩,[],[],16⟩
def t10 : Pass := ⟨⟨⟨71,97,29,29,12,6,118⟩,12⟩,[⟨⟨68,93,28,28,12,6,118⟩,11⟩],[],19⟩
def t11 : Pass := ⟨⟨⟨68,93,27,27,12,5,119⟩,12⟩,[],[],22⟩
def t12 : Pass := ⟨⟨⟨65,89,26,26,12,5,136⟩,12⟩,[],[],25⟩
def t13 : Pass := ⟨⟨⟨65,89,26,26,12,5,155⟩,13⟩,[],[],39⟩
private theorem h1 : ∀ x ∈ t1.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe0, (List.forall_mem_cons.mpr ⟨probe1, (List.forall_mem_cons.mpr ⟨probe2, (List.forall_mem_cons.mpr ⟨probe3, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h2 : ∀ x ∈ t2.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe4, (List.forall_mem_cons.mpr ⟨probe5, (List.forall_mem_cons.mpr ⟨probe6, (List.forall_mem_cons.mpr ⟨probe4, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h3 : ∀ x ∈ t3.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe7, (List.forall_mem_cons.mpr ⟨probe8, (List.forall_mem_cons.mpr ⟨probe9, (List.forall_mem_cons.mpr ⟨probe10, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h4 : ∀ x ∈ t4.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe11, (List.forall_mem_cons.mpr ⟨probe12, (List.forall_mem_cons.mpr ⟨probe13, (List.forall_mem_cons.mpr ⟨probe14, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h5 : ∀ x ∈ t5.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe15, (List.forall_mem_cons.mpr ⟨probe16, (List.forall_mem_cons.mpr ⟨probe17, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)
private theorem h6 : ∀ x ∈ t6.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe18, (List.forall_mem_cons.mpr ⟨probe19, (List.forall_mem_cons.mpr ⟨probe20, (List.forall_mem_cons.mpr ⟨probe21, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h7 : ∀ x ∈ t7.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe22, (List.forall_mem_cons.mpr ⟨probe23, (List.forall_mem_cons.mpr ⟨probe24, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)
private theorem h8 : ∀ x ∈ t8.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe25, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h9 : ∀ x ∈ t9.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe26, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h10 : ∀ x ∈ t10.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe27, (List.forall_mem_cons.mpr ⟨probe28, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)
private theorem h11 : ∀ x ∈ t11.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe29, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h12 : ∀ x ∈ t12.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe30, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h13 : ∀ x ∈ t13.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe31, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
theorem c13 : Credit W b D 39 0 := .last (by decide +kernel)
private theorem c12 : Credit W b D 25 5566965439000000 := .hop (s := t13) (t := 0) h13 (by decide +kernel) c13
private theorem c11 : Credit W b D 22 6866092928000000 := .hop (s := t12) (t := 5566965439000000) h12 (by decide +kernel) c12
private theorem c10 : Credit W b D 19 8301637943000000 := .hop (s := t11) (t := 6866092928000000) h11 (by decide +kernel) c11
private theorem c9 : Credit W b D 16 9957159492000000 := .hop (s := t10) (t := 8301637943000000) h10 (by decide +kernel) c10
private theorem c8 : Credit W b D 13 11966004689000000 := .hop (s := t9) (t := 9957159492000000) h9 (by decide +kernel) c9
private theorem c7 : Credit W b D 10 14818580405000000 := .hop (s := t8) (t := 11966004689000000) h8 (by decide +kernel) c8
private theorem c6 : Credit W b D 8 17921845355000000 := .hop (s := t7) (t := 14818580405000000) h7 (by decide +kernel) c7
private theorem c5 : Credit W b D 6 22631484678000000 := .hop (s := t6) (t := 17921845355000000) h6 (by decide +kernel) c6
private theorem c4 : Credit W b D 5 28167592644000000 := .hop (s := t5) (t := 22631484678000000) h5 (by decide +kernel) c5
private theorem c3 : Credit W b D 4 38066229619000000 := .hop (s := t4) (t := 28167592644000000) h4 (by decide +kernel) c4
private theorem c2 : Credit W b D 3 50927338451000000 := .hop (s := t3) (t := 38066229619000000) h3 (by decide +kernel) c3
private theorem c1 : Credit W b D 2 69259184339000000 := .hop (s := t2) (t := 50927338451000000) h2 (by decide +kernel) c2
private theorem c0 : Credit W b D 1 105995905980000000 := .hop (s := t1) (t := 69259184339000000) h1 (by decide +kernel) c1
theorem std : Standard W b D 1 105995905980000000 229152288703000000 := by decide +kernel
theorem boxes : Reserve W b D 1 229152288703000000 0 2 D.z.cap.1.1 D.z.cap.1.2.2.2 :=
  Reserve.byW (x₀ := 46)
    (Reserve.free (by decide +kernel))
    (Reserve.byD (x₀ := 142)
      (Reserve.byW (x₀ := 68)
        (Reserve.free (by decide +kernel))
        (Reserve.pay c0 (by decide +kernel) (by decide +kernel)))
      (Reserve.byW (x₀ := 68)
        (Reserve.byD (x₀ := 214)
          (Reserve.free (by decide +kernel))
          (Reserve.byW (x₀ := 57)
            (Reserve.pay c0 (by decide +kernel) (by decide +kernel))
            (Reserve.byD (x₀ := 250)
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))))
        (Reserve.byD (x₀ := 214)
          (Reserve.byD (x₀ := 178)
            (Reserve.byW (x₀ := 79)
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
            (Reserve.byW (x₀ := 79)
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
              (Reserve.byD (x₀ := 196)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.byW (x₀ := 85)
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel))))))
          (Reserve.byW (x₀ := 79)
            (Reserve.byD (x₀ := 250)
              (Reserve.byW (x₀ := 74)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.byD (x₀ := 232)
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel))))
              (Reserve.byW (x₀ := 74)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.byD (x₀ := 268)
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel)))))
            (Reserve.byD (x₀ := 250)
              (Reserve.byW (x₀ := 85)
                (Reserve.byD (x₀ := 232)
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                  (Reserve.byW (x₀ := 82)
                    (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                    (Reserve.pay c2 (by decide +kernel) (by decide +kernel))))
                (Reserve.byD (x₀ := 232)
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                  (Reserve.byD (x₀ := 241)
                    (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                    (Reserve.pay c3 (by decide +kernel) (by decide +kernel)))))
              (Reserve.byW (x₀ := 85)
                (Reserve.byD (x₀ := 268)
                  (Reserve.byW (x₀ := 82)
                    (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                    (Reserve.pay c3 (by decide +kernel) (by decide +kernel)))
                  (Reserve.byW (x₀ := 82)
                    (Reserve.pay c3 (by decide +kernel) (by decide +kernel))
                    (Reserve.pay c4 (by decide +kernel) (by decide +kernel))))
                (Reserve.byD (x₀ := 268)
                  (Reserve.byD (x₀ := 259)
                    (Reserve.pay c3 (by decide +kernel) (by decide +kernel))
                    (Reserve.pay c4 (by decide +kernel) (by decide +kernel)))
                  (Reserve.pay c4 (by decide +kernel) (by decide +kernel)))))))))
theorem paid : Plane W0 v 40840000000000000 0 0 63 19 :=
  BillBox.done ⟨6,229152288703000000,⟨_,_,c0,std,boxes⟩,by decide +kernel⟩
end Route2
namespace Route3
def v : Class4 := ((9,0,1,4),0)
def W := fitWindow W0 0 0 6
def D := rowSet W v
def b := zone W.hi v
def t1 : Pass := ⟨⟨⟨195,265,85,85,39,93,187⟩,6⟩,[⟨⟨155,211,67,67,32,72,145⟩,3⟩, ⟨⟨141,192,61,61,28,65,131⟩,2⟩],[⟨⟨194,264,85,85,40,87,175⟩,6⟩],2⟩
def t2 : Pass := ⟨⟨⟨193,263,84,84,38,64,194⟩,14⟩,[⟨⟨141,192,60,60,28,47,143⟩,7⟩, ⟨⟨115,156,50,50,23,37,113⟩,4⟩],[⟨⟨193,263,84,84,38,64,194⟩,14⟩],3⟩
def t3 : Pass := ⟨⟨⟨186,254,79,79,35,51,207⟩,20⟩,[⟨⟨153,209,65,65,30,42,171⟩,14⟩, ⟨⟨112,153,48,48,22,30,123⟩,7⟩],[⟨⟨195,266,84,84,38,53,215⟩,22⟩],4⟩
def t4 : Pass := ⟨⟨⟨158,215,67,67,30,36,184⟩,20⟩,[⟨⟨117,159,50,50,23,26,134⟩,11⟩, ⟨⟨98,134,41,41,19,23,119⟩,7⟩],[⟨⟨195,266,84,84,38,46,234⟩,29⟩],5⟩
def t5 : Pass := ⟨⟨⟨183,250,75,75,28,39,239⟩,28⟩,[⟨⟨130,178,54,54,25,27,167⟩,17⟩, ⟨⟨97,132,41,41,18,20,125⟩,9⟩],[],6⟩
def t6 : Pass := ⟨⟨⟨112,153,47,47,20,20,146⟩,15⟩,[⟨⟨97,132,41,41,19,17,125⟩,11⟩, ⟨⟨91,125,37,37,17,17,125⟩,9⟩],[⟨⟨193,264,82,82,37,35,251⟩,40⟩],8⟩
def t7 : Pass := ⟨⟨⟨112,153,45,45,18,18,170⟩,18⟩,[⟨⟨96,131,40,40,18,15,143⟩,14⟩, ⟨⟨86,118,36,36,17,13,125⟩,11⟩],[],10⟩
def t8 : Pass := ⟨⟨⟨93,127,38,38,15,12,142⟩,15⟩,[],[],13⟩
def t9 : Pass := ⟨⟨⟨80,109,32,32,13,8,125⟩,13⟩,[],[],16⟩
def t10 : Pass := ⟨⟨⟨71,97,29,29,12,6,118⟩,12⟩,[⟨⟨68,93,28,28,12,6,118⟩,11⟩],[],19⟩
def t11 : Pass := ⟨⟨⟨68,93,27,27,12,5,119⟩,12⟩,[],[],22⟩
def t12 : Pass := ⟨⟨⟨65,89,26,26,12,5,136⟩,12⟩,[],[],25⟩
def t13 : Pass := ⟨⟨⟨65,89,26,26,12,5,155⟩,13⟩,[],[],39⟩
private theorem h1 : ∀ x ∈ t1.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe0, (List.forall_mem_cons.mpr ⟨probe1, (List.forall_mem_cons.mpr ⟨probe2, (List.forall_mem_cons.mpr ⟨probe3, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h2 : ∀ x ∈ t2.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe4, (List.forall_mem_cons.mpr ⟨probe5, (List.forall_mem_cons.mpr ⟨probe6, (List.forall_mem_cons.mpr ⟨probe4, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h3 : ∀ x ∈ t3.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe7, (List.forall_mem_cons.mpr ⟨probe8, (List.forall_mem_cons.mpr ⟨probe9, (List.forall_mem_cons.mpr ⟨probe10, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h4 : ∀ x ∈ t4.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe11, (List.forall_mem_cons.mpr ⟨probe12, (List.forall_mem_cons.mpr ⟨probe13, (List.forall_mem_cons.mpr ⟨probe14, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h5 : ∀ x ∈ t5.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe15, (List.forall_mem_cons.mpr ⟨probe16, (List.forall_mem_cons.mpr ⟨probe17, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)
private theorem h6 : ∀ x ∈ t6.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe18, (List.forall_mem_cons.mpr ⟨probe19, (List.forall_mem_cons.mpr ⟨probe20, (List.forall_mem_cons.mpr ⟨probe21, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h7 : ∀ x ∈ t7.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe22, (List.forall_mem_cons.mpr ⟨probe23, (List.forall_mem_cons.mpr ⟨probe24, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)
private theorem h8 : ∀ x ∈ t8.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe25, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h9 : ∀ x ∈ t9.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe26, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h10 : ∀ x ∈ t10.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe27, (List.forall_mem_cons.mpr ⟨probe28, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)
private theorem h11 : ∀ x ∈ t11.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe29, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h12 : ∀ x ∈ t12.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe30, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h13 : ∀ x ∈ t13.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe31, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
theorem c13 : Credit W b D 39 0 := .last (by decide +kernel)
private theorem c12 : Credit W b D 25 5566965439000000 := .hop (s := t13) (t := 0) h13 (by decide +kernel) c13
private theorem c11 : Credit W b D 22 6866092928000000 := .hop (s := t12) (t := 5566965439000000) h12 (by decide +kernel) c12
private theorem c10 : Credit W b D 19 8301637943000000 := .hop (s := t11) (t := 6866092928000000) h11 (by decide +kernel) c11
private theorem c9 : Credit W b D 16 9957159492000000 := .hop (s := t10) (t := 8301637943000000) h10 (by decide +kernel) c10
private theorem c8 : Credit W b D 13 11966004689000000 := .hop (s := t9) (t := 9957159492000000) h9 (by decide +kernel) c9
private theorem c7 : Credit W b D 10 14818580405000000 := .hop (s := t8) (t := 11966004689000000) h8 (by decide +kernel) c8
private theorem c6 : Credit W b D 8 17921845355000000 := .hop (s := t7) (t := 14818580405000000) h7 (by decide +kernel) c7
private theorem c5 : Credit W b D 6 22631484678000000 := .hop (s := t6) (t := 17921845355000000) h6 (by decide +kernel) c6
private theorem c4 : Credit W b D 5 28167592644000000 := .hop (s := t5) (t := 22631484678000000) h5 (by decide +kernel) c5
private theorem c3 : Credit W b D 4 35207885662000000 := .hop (s := t4) (t := 28167592644000000) h4 (by decide +kernel) c4
private theorem c2 : Credit W b D 3 45140906411000000 := .hop (s := t3) (t := 35207885662000000) h3 (by decide +kernel) c3
private theorem c1 : Credit W b D 2 61039892475000000 := .hop (s := t2) (t := 45140906411000000) h2 (by decide +kernel) c2
private theorem c0 : Credit W b D 1 94609349927000000 := .hop (s := t1) (t := 61039892475000000) h1 (by decide +kernel) c1
theorem std : Standard W b D 1 94609349927000000 205262288703000000 := by decide +kernel
theorem boxes : Reserve W b D 1 205262288703000000 0 2 D.z.cap.1.1 D.z.cap.1.2.2.2 :=
  Reserve.byW (x₀ := 45)
    (Reserve.free (by decide +kernel))
    (Reserve.byD (x₀ := 138)
      (Reserve.byW (x₀ := 67)
        (Reserve.free (by decide +kernel))
        (Reserve.pay c0 (by decide +kernel) (by decide +kernel)))
      (Reserve.byW (x₀ := 67)
        (Reserve.byD (x₀ := 208)
          (Reserve.free (by decide +kernel))
          (Reserve.byW (x₀ := 56)
            (Reserve.pay c0 (by decide +kernel) (by decide +kernel))
            (Reserve.byD (x₀ := 243)
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))))
        (Reserve.byD (x₀ := 208)
          (Reserve.byD (x₀ := 173)
            (Reserve.byW (x₀ := 78)
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
            (Reserve.byW (x₀ := 78)
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
              (Reserve.byD (x₀ := 191)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))))
          (Reserve.byW (x₀ := 78)
            (Reserve.byD (x₀ := 243)
              (Reserve.byW (x₀ := 73)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.byD (x₀ := 226)
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel))))
              (Reserve.byW (x₀ := 73)
                (Reserve.byW (x₀ := 70)
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
                (Reserve.byD (x₀ := 260)
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel)))))
            (Reserve.byD (x₀ := 243)
              (Reserve.byW (x₀ := 83)
                (Reserve.byD (x₀ := 226)
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel)))
                (Reserve.byD (x₀ := 226)
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel))))
              (Reserve.byW (x₀ := 83)
                (Reserve.byD (x₀ := 260)
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c3 (by decide +kernel) (by decide +kernel)))
                (Reserve.byD (x₀ := 260)
                  (Reserve.pay c3 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c5 (by decide +kernel) (by decide +kernel)))))))))
theorem paid : Plane W0 v 64730000000000000 0 0 63 19 :=
  BillBox.done ⟨6,205262288703000000,⟨_,_,c0,std,boxes⟩,by decide +kernel⟩
end Route3
end Bank3281

end Koala7049
