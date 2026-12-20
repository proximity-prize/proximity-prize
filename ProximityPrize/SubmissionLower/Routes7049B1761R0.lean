import ProximityPrize.SubmissionLower.Window7049B1761

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 28000
namespace Koala7049
open Koala7000.Plucker.Sliced
open Koala7000.MiddleBanks
open Koala7014.ReverseCheck Koala7014.Bezout4Cap Koala7014.CascadePair.Surface
open Koala7039 Koala7049.Facts
namespace Bank1761
namespace Route0
def v : Class4 := ((0,0,0,0),0)
def W := fitWindow W0 0 0 5
def D := rowSet W v
def b := zone W.hi v
def t1 : Pass := ⟨⟨⟨176,239,77,77,36,78,157⟩,4⟩,[⟨⟨167,227,73,73,34,74,149⟩,3⟩, ⟨⟨158,215,69,69,32,75,151⟩,2⟩],[⟨⟨176,239,77,77,36,78,157⟩,4⟩],2⟩
def t2 : Pass := ⟨⟨⟨173,236,74,74,35,58,176⟩,10⟩,[⟨⟨142,193,62,62,29,48,146⟩,5⟩, ⟨⟨130,177,57,57,27,50,152⟩,3⟩],[⟨⟨171,233,75,75,34,54,164⟩,10⟩],3⟩
def t3 : Pass := ⟨⟨⟨174,237,76,76,36,47,191⟩,17⟩,[⟨⟨141,192,61,61,28,38,155⟩,9⟩, ⟨⟨122,166,53,53,24,36,147⟩,5⟩],[⟨⟨175,238,76,76,35,45,183⟩,17⟩],4⟩
def t4 : Pass := ⟨⟨⟨176,239,76,76,35,40,204⟩,23⟩,[⟨⟨135,184,58,58,26,30,154⟩,11⟩, ⟨⟨120,163,51,51,24,30,154⟩,7⟩],[⟨⟨176,239,76,76,35,40,204⟩,23⟩],5⟩
def t5 : Pass := ⟨⟨⟨175,238,76,76,35,39,239⟩,28⟩,[⟨⟨134,182,58,58,27,27,167⟩,14⟩, ⟨⟨119,162,50,50,23,25,155⟩,9⟩],[⟨⟨175,238,76,76,35,39,239⟩,28⟩],6⟩
def t6 : Pass := ⟨⟨⟨175,239,74,74,30,33,237⟩,30⟩,[⟨⟨134,183,58,58,27,24,174⟩,17⟩, ⟨⟨118,161,50,50,22,22,160⟩,11⟩],[],7⟩
def t7 : Pass := ⟨⟨⟨121,165,51,51,23,20,167⟩,14⟩,[⟨⟨112,152,48,48,22,18,151⟩,11⟩],[⟨⟨175,238,76,76,35,29,239⟩,37⟩],9⟩
def t8 : Pass := ⟨⟨⟨116,158,50,50,22,16,169⟩,16⟩,[⟨⟨112,153,47,47,22,16,169⟩,14⟩],[⟨⟨175,239,74,74,34,24,249⟩,43⟩],11⟩
def t9 : Pass := ⟨⟨⟨117,160,49,49,23,15,191⟩,19⟩,[⟨⟨112,152,48,48,22,14,179⟩,17⟩],[⟨⟨174,237,75,75,34,20,251⟩,49⟩],13⟩
def t10 : Pass := ⟨⟨⟨116,158,49,49,21,12,181⟩,21⟩,[⟨⟨108,148,45,45,21,12,181⟩,17⟩],[],15⟩
def t11 : Pass := ⟨⟨⟨110,150,46,46,20,11,191⟩,20⟩,[],[],18⟩
def t12 : Pass := ⟨⟨⟨110,150,46,46,21,9,189⟩,23⟩,[],[],21⟩
def t13 : Pass := ⟨⟨⟨103,140,43,43,20,8,197⟩,21⟩,[],[],24⟩
def t14 : Pass := ⟨⟨⟨104,142,44,44,20,7,199⟩,24⟩,[],[],30⟩
private theorem h1 : ∀ x ∈ t1.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe0, (List.forall_mem_cons.mpr ⟨probe1, (List.forall_mem_cons.mpr ⟨probe2, (List.forall_mem_cons.mpr ⟨probe0, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h2 : ∀ x ∈ t2.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe3, (List.forall_mem_cons.mpr ⟨probe4, (List.forall_mem_cons.mpr ⟨probe5, (List.forall_mem_cons.mpr ⟨probe6, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h3 : ∀ x ∈ t3.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe7, (List.forall_mem_cons.mpr ⟨probe8, (List.forall_mem_cons.mpr ⟨probe9, (List.forall_mem_cons.mpr ⟨probe10, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h4 : ∀ x ∈ t4.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe11, (List.forall_mem_cons.mpr ⟨probe12, (List.forall_mem_cons.mpr ⟨probe13, (List.forall_mem_cons.mpr ⟨probe11, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h5 : ∀ x ∈ t5.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe14, (List.forall_mem_cons.mpr ⟨probe15, (List.forall_mem_cons.mpr ⟨probe16, (List.forall_mem_cons.mpr ⟨probe14, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h6 : ∀ x ∈ t6.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe17, (List.forall_mem_cons.mpr ⟨probe18, (List.forall_mem_cons.mpr ⟨probe19, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)
private theorem h7 : ∀ x ∈ t7.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe20, (List.forall_mem_cons.mpr ⟨probe21, (List.forall_mem_cons.mpr ⟨probe22, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)
private theorem h8 : ∀ x ∈ t8.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe23, (List.forall_mem_cons.mpr ⟨probe24, (List.forall_mem_cons.mpr ⟨probe25, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)
private theorem h9 : ∀ x ∈ t9.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe26, (List.forall_mem_cons.mpr ⟨probe27, (List.forall_mem_cons.mpr ⟨probe28, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)
private theorem h10 : ∀ x ∈ t10.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe29, (List.forall_mem_cons.mpr ⟨probe30, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)
private theorem h11 : ∀ x ∈ t11.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe31, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h12 : ∀ x ∈ t12.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe32, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h13 : ∀ x ∈ t13.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe33, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h14 : ∀ x ∈ t14.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe34, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
theorem c14 : Credit W b D 30 0 := .last (by decide +kernel)
private theorem c13 : Credit W b D 24 5505361441000000 := .hop (s := t14) (t := 0) h14 (by decide +kernel) c14
private theorem c12 : Credit W b D 21 8504254003000000 := .hop (s := t13) (t := 5505361441000000) h13 (by decide +kernel) c13
private theorem c11 : Credit W b D 18 11800288133000000 := .hop (s := t12) (t := 8504254003000000) h12 (by decide +kernel) c12
private theorem c10 : Credit W b D 15 15564563365000000 := .hop (s := t11) (t := 11800288133000000) h11 (by decide +kernel) c11
private theorem c9 : Credit W b D 13 18835937147000000 := .hop (s := t10) (t := 15564563365000000) h10 (by decide +kernel) c10
private theorem c8 : Credit W b D 11 22648963671000000 := .hop (s := t9) (t := 18835937147000000) h9 (by decide +kernel) c9
private theorem c7 : Credit W b D 9 27200960116000000 := .hop (s := t8) (t := 22648963671000000) h8 (by decide +kernel) c8
private theorem c6 : Credit W b D 7 32882363654000000 := .hop (s := t7) (t := 27200960116000000) h7 (by decide +kernel) c7
private theorem c5 : Credit W b D 6 38711637683000000 := .hop (s := t6) (t := 32882363654000000) h6 (by decide +kernel) c6
private theorem c4 : Credit W b D 5 48579908083000000 := .hop (s := t5) (t := 38711637683000000) h5 (by decide +kernel) c5
private theorem c3 : Credit W b D 4 61035479027000000 := .hop (s := t4) (t := 48579908083000000) h4 (by decide +kernel) c4
private theorem c2 : Credit W b D 3 76394301325000000 := .hop (s := t3) (t := 61035479027000000) h3 (by decide +kernel) c3
private theorem c1 : Credit W b D 2 98646455717000000 := .hop (s := t2) (t := 76394301325000000) h2 (by decide +kernel) c2
private theorem c0 : Credit W b D 1 146369238380000000 := .hop (s := t1) (t := 98646455717000000) h1 (by decide +kernel) c1
theorem std : Standard W b D 1 146369238380000000 263048431527000000 := by decide +kernel
theorem boxes : Reserve W b D 1 263048431527000000 0 2 D.z.cap.1.1 D.z.cap.1.2.2.2 :=
  Reserve.byW (x₀ := 50)
    (Reserve.byW (x₀ := 26)
      (Reserve.free (by decide +kernel))
      (Reserve.byD (x₀ := 151)
        (Reserve.free (by decide +kernel))
        (Reserve.byW (x₀ := 38)
          (Reserve.free (by decide +kernel))
          (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))))
    (Reserve.byD (x₀ := 151)
      (Reserve.byD (x₀ := 75)
        (Reserve.pay c0 (by decide +kernel) (by decide +kernel))
        (Reserve.byD (x₀ := 113)
          (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
          (Reserve.byW (x₀ := 74)
            (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
            (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))))
      (Reserve.byW (x₀ := 74)
        (Reserve.byD (x₀ := 227)
          (Reserve.byW (x₀ := 62)
            (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
            (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
          (Reserve.byW (x₀ := 62)
            (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
            (Reserve.byW (x₀ := 68)
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
              (Reserve.byD (x₀ := 265)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c2 (by decide +kernel) (by decide +kernel))))))
        (Reserve.byD (x₀ := 227)
          (Reserve.byD (x₀ := 189)
            (Reserve.byW (x₀ := 86)
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
              (Reserve.pay c2 (by decide +kernel) (by decide +kernel)))
            (Reserve.byW (x₀ := 86)
              (Reserve.byW (x₀ := 80)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
              (Reserve.byD (x₀ := 208)
                (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                (Reserve.byW (x₀ := 92)
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c14 (by decide +kernel) (by decide +kernel))))))
          (Reserve.byW (x₀ := 86)
            (Reserve.byD (x₀ := 265)
              (Reserve.byW (x₀ := 80)
                (Reserve.byD (x₀ := 246)
                  (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel)))
                (Reserve.byD (x₀ := 246)
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                  (Reserve.byW (x₀ := 83)
                    (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                    (Reserve.pay c2 (by decide +kernel) (by decide +kernel)))))
              (Reserve.byW (x₀ := 80)
                (Reserve.byD (x₀ := 284)
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel)))
                (Reserve.byD (x₀ := 284)
                  (Reserve.byW (x₀ := 83)
                    (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                    (Reserve.byD (x₀ := 275)
                      (Reserve.pay c3 (by decide +kernel) (by decide +kernel))
                      (Reserve.pay c3 (by decide +kernel) (by decide +kernel))))
                  (Reserve.byW (x₀ := 83)
                    (Reserve.pay c3 (by decide +kernel) (by decide +kernel))
                    (Reserve.pay c4 (by decide +kernel) (by decide +kernel))))))
            (Reserve.byD (x₀ := 265)
              (Reserve.byW (x₀ := 92)
                (Reserve.byD (x₀ := 246)
                  (Reserve.byW (x₀ := 89)
                    (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                    (Reserve.pay c3 (by decide +kernel) (by decide +kernel)))
                  (Reserve.byW (x₀ := 89)
                    (Reserve.pay c3 (by decide +kernel) (by decide +kernel))
                    (Reserve.pay c4 (by decide +kernel) (by decide +kernel))))
                (Reserve.pay c14 (by decide +kernel) (by decide +kernel)))
              (Reserve.byW (x₀ := 92)
                (Reserve.byD (x₀ := 284)
                  (Reserve.byW (x₀ := 89)
                    (Reserve.byD (x₀ := 275)
                      (Reserve.pay c4 (by decide +kernel) (by decide +kernel))
                      (Reserve.pay c4 (by decide +kernel) (by decide +kernel)))
                    (Reserve.pay c4 (by decide +kernel) (by decide +kernel)))
                  (Reserve.byW (x₀ := 89)
                    (Reserve.pay c5 (by decide +kernel) (by decide +kernel))
                    (Reserve.pay c5 (by decide +kernel) (by decide +kernel))))
                (Reserve.pay c14 (by decide +kernel) (by decide +kernel))))))))
theorem paid : Plane W0 v 0 0 0 109 34 :=
  BillBox.done ⟨5,263048431527000000,⟨_,_,c0,std,boxes⟩,by decide +kernel⟩
end Route0
end Bank1761

end Koala7049
