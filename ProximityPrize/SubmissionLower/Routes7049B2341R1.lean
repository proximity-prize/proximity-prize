import ProximityPrize.SubmissionLower.Window7049B2341

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 28000
namespace Koala7049
open Koala7000.Plucker.Sliced
open Koala7000.MiddleBanks
open Koala7014.ReverseCheck Koala7014.Bezout4Cap Koala7014.CascadePair.Surface
open Koala7039 Koala7049.Facts
namespace Bank2341
namespace Route2
def v : Class4 := ((7,0,1,2),0)
def W := fitWindow W0 0 0 6
def D := rowSet W v
def b := zone W.hi v
def t1 : Pass := ⟨⟨⟨173,236,75,75,36,80,161⟩,4⟩,[⟨⟨150,204,66,66,31,66,133⟩,2⟩],[⟨⟨172,234,76,76,35,76,153⟩,4⟩],2⟩
def t2 : Pass := ⟨⟨⟨181,247,78,78,36,61,185⟩,12⟩,[⟨⟨148,202,64,64,29,48,146⟩,7⟩, ⟨⟨126,172,55,55,25,41,125⟩,4⟩],[⟨⟨181,247,78,78,36,61,185⟩,12⟩],3⟩
def t3 : Pass := ⟨⟨⟨182,248,78,78,36,52,211⟩,19⟩,[⟨⟨134,183,57,57,27,37,151⟩,9⟩, ⟨⟨112,152,48,48,22,30,123⟩,5⟩],[⟨⟨182,248,78,78,36,52,211⟩,19⟩],4⟩
def t4 : Pass := ⟨⟨⟨184,251,79,79,36,43,219⟩,26⟩,[⟨⟨140,191,59,59,27,33,169⟩,14⟩, ⟨⟨109,148,47,47,21,24,124⟩,7⟩],[⟨⟨184,251,79,79,36,43,219⟩,26⟩],5⟩
def t5 : Pass := ⟨⟨⟨182,248,78,78,36,39,239⟩,31⟩,[⟨⟨138,188,58,58,27,29,179⟩,17⟩, ⟨⟨108,147,46,46,21,21,131⟩,9⟩],[⟨⟨182,248,78,78,35,38,233⟩,31⟩],6⟩
def t6 : Pass := ⟨⟨⟨105,143,44,44,20,19,139⟩,10⟩,[⟨⟨101,137,43,43,20,18,132⟩,9⟩, ⟨⟨93,127,40,40,18,17,125⟩,7⟩],[⟨⟨184,251,80,80,36,34,244⟩,37⟩],7⟩
def t7 : Pass := ⟨⟨⟨126,172,53,53,24,21,175⟩,19⟩,[⟨⟨111,152,47,47,22,19,159⟩,14⟩, ⟨⟨102,139,43,43,20,17,143⟩,11⟩],[⟨⟨184,251,78,78,36,31,255⟩,41⟩],9⟩
def t8 : Pass := ⟨⟨⟨120,163,51,51,23,17,179⟩,21⟩,[⟨⟨111,151,46,46,21,16,169⟩,17⟩, ⟨⟨102,139,43,43,19,14,149⟩,14⟩],[⟨⟨183,250,78,78,35,24,249⟩,48⟩],11⟩
def t9 : Pass := ⟨⟨⟨111,152,46,46,20,14,179⟩,20⟩,[⟨⟨103,141,43,43,20,13,167⟩,17⟩, ⟨⟨96,131,40,40,18,12,155⟩,14⟩],[],12⟩
def t10 : Pass := ⟨⟨⟨104,142,43,43,18,12,168⟩,18⟩,[],[],16⟩
def t11 : Pass := ⟨⟨⟨95,130,39,39,18,9,169⟩,18⟩,[],[],19⟩
def t12 : Pass := ⟨⟨⟨86,117,36,36,16,7,159⟩,16⟩,[],[],22⟩
def t13 : Pass := ⟨⟨⟨87,119,36,36,16,6,160⟩,18⟩,[⟨⟨86,117,35,35,16,6,160⟩,17⟩],[],26⟩
def t14 : Pass := ⟨⟨⟨79,108,32,32,14,5,161⟩,15⟩,[⟨⟨76,104,32,32,14,5,158⟩,14⟩],[],33⟩
private theorem h1 : ∀ x ∈ t1.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe0, (List.forall_mem_cons.mpr ⟨probe1, (List.forall_mem_cons.mpr ⟨probe2, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)
private theorem h2 : ∀ x ∈ t2.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe3, (List.forall_mem_cons.mpr ⟨probe4, (List.forall_mem_cons.mpr ⟨probe5, (List.forall_mem_cons.mpr ⟨probe3, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h3 : ∀ x ∈ t3.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe6, (List.forall_mem_cons.mpr ⟨probe7, (List.forall_mem_cons.mpr ⟨probe8, (List.forall_mem_cons.mpr ⟨probe6, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h4 : ∀ x ∈ t4.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe9, (List.forall_mem_cons.mpr ⟨probe10, (List.forall_mem_cons.mpr ⟨probe11, (List.forall_mem_cons.mpr ⟨probe9, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h5 : ∀ x ∈ t5.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe12, (List.forall_mem_cons.mpr ⟨probe13, (List.forall_mem_cons.mpr ⟨probe14, (List.forall_mem_cons.mpr ⟨probe15, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h6 : ∀ x ∈ t6.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe16, (List.forall_mem_cons.mpr ⟨probe17, (List.forall_mem_cons.mpr ⟨probe18, (List.forall_mem_cons.mpr ⟨probe19, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h7 : ∀ x ∈ t7.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe20, (List.forall_mem_cons.mpr ⟨probe21, (List.forall_mem_cons.mpr ⟨probe22, (List.forall_mem_cons.mpr ⟨probe23, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h8 : ∀ x ∈ t8.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe24, (List.forall_mem_cons.mpr ⟨probe25, (List.forall_mem_cons.mpr ⟨probe26, (List.forall_mem_cons.mpr ⟨probe27, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h9 : ∀ x ∈ t9.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe28, (List.forall_mem_cons.mpr ⟨probe29, (List.forall_mem_cons.mpr ⟨probe30, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)
private theorem h10 : ∀ x ∈ t10.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe31, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h11 : ∀ x ∈ t11.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe32, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h12 : ∀ x ∈ t12.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe33, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h13 : ∀ x ∈ t13.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe34, (List.forall_mem_cons.mpr ⟨probe35, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)
private theorem h14 : ∀ x ∈ t14.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe36, (List.forall_mem_cons.mpr ⟨probe37, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)
theorem c14 : Credit W b D 33 0 := .last (by decide +kernel)
private theorem c13 : Credit W b D 26 4300072158000000 := .hop (s := t14) (t := 0) h14 (by decide +kernel) c14
private theorem c12 : Credit W b D 22 7058884675000000 := .hop (s := t13) (t := 4300072158000000) h13 (by decide +kernel) c13
private theorem c11 : Credit W b D 19 9348494153000000 := .hop (s := t12) (t := 7058884675000000) h12 (by decide +kernel) c12
private theorem c10 : Credit W b D 16 11965570286000000 := .hop (s := t11) (t := 9348494153000000) h11 (by decide +kernel) c11
private theorem c9 : Credit W b D 12 16437124964000000 := .hop (s := t10) (t := 11965570286000000) h10 (by decide +kernel) c10
private theorem c8 : Credit W b D 11 17917868307000000 := .hop (s := t9) (t := 16437124964000000) h9 (by decide +kernel) c9
private theorem c7 : Credit W b D 9 21680365024000000 := .hop (s := t8) (t := 17917868307000000) h8 (by decide +kernel) c8
private theorem c6 : Credit W b D 7 26588248455000000 := .hop (s := t7) (t := 21680365024000000) h7 (by decide +kernel) c7
private theorem c5 : Credit W b D 6 29891547370000000 := .hop (s := t6) (t := 26588248455000000) h6 (by decide +kernel) c6
private theorem c4 : Credit W b D 5 38460512092000000 := .hop (s := t5) (t := 29891547370000000) h5 (by decide +kernel) c5
private theorem c3 : Credit W b D 4 48617295787000000 := .hop (s := t4) (t := 38460512092000000) h4 (by decide +kernel) c4
private theorem c2 : Credit W b D 3 61432521653000000 := .hop (s := t3) (t := 48617295787000000) h3 (by decide +kernel) c3
private theorem c1 : Credit W b D 2 80132957533000000 := .hop (s := t2) (t := 61432521653000000) h2 (by decide +kernel) c2
private theorem c0 : Credit W b D 1 123774154587000000 := .hop (s := t1) (t := 80132957533000000) h1 (by decide +kernel) c1
theorem std : Standard W b D 1 123774154587000000 236704659058000000 := by decide +kernel
theorem boxes : Reserve W b D 1 236704659058000000 0 2 D.z.cap.1.1 D.z.cap.1.2.2.2 :=
  Reserve.byW (x₀ := 45)
    (Reserve.free (by decide +kernel))
    (Reserve.byD (x₀ := 136)
      (Reserve.byW (x₀ := 67)
        (Reserve.free (by decide +kernel))
        (Reserve.pay c0 (by decide +kernel) (by decide +kernel)))
      (Reserve.byW (x₀ := 67)
        (Reserve.byD (x₀ := 205)
          (Reserve.free (by decide +kernel))
          (Reserve.byW (x₀ := 56)
            (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
            (Reserve.byD (x₀ := 239)
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))))
        (Reserve.byD (x₀ := 205)
          (Reserve.byD (x₀ := 171)
            (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
            (Reserve.byW (x₀ := 78)
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))))
          (Reserve.byW (x₀ := 78)
            (Reserve.byD (x₀ := 239)
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
              (Reserve.byW (x₀ := 73)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c2 (by decide +kernel) (by decide +kernel))))
            (Reserve.byD (x₀ := 239)
              (Reserve.byW (x₀ := 84)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c2 (by decide +kernel) (by decide +kernel)))
              (Reserve.byW (x₀ := 84)
                (Reserve.byD (x₀ := 256)
                  (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c3 (by decide +kernel) (by decide +kernel)))
                (Reserve.byD (x₀ := 256)
                  (Reserve.pay c3 (by decide +kernel) (by decide +kernel))
                  (Reserve.pay c5 (by decide +kernel) (by decide +kernel)))))))))
theorem paid : Plane W0 v 30530000000000000 0 0 87 27 :=
  BillBox.done ⟨6,236704659058000000,⟨_,_,c0,std,boxes⟩,by decide +kernel⟩
end Route2
namespace Route3
def v : Class4 := ((7,0,1,3),0)
def W := fitWindow W0 0 0 6
def D := rowSet W v
def b := zone W.hi v
def t1 : Pass := ⟨⟨⟨173,236,75,75,36,80,161⟩,4⟩,[⟨⟨150,204,66,66,31,66,133⟩,2⟩],[⟨⟨172,234,76,76,35,76,153⟩,4⟩],2⟩
def t2 : Pass := ⟨⟨⟨181,247,78,78,36,61,185⟩,12⟩,[⟨⟨148,202,64,64,29,48,146⟩,7⟩, ⟨⟨126,172,55,55,25,41,125⟩,4⟩],[⟨⟨181,247,78,78,36,61,185⟩,12⟩],3⟩
def t3 : Pass := ⟨⟨⟨182,248,78,78,36,52,211⟩,19⟩,[⟨⟨134,183,57,57,27,37,151⟩,9⟩, ⟨⟨112,152,48,48,22,30,123⟩,5⟩],[⟨⟨182,248,78,78,36,52,211⟩,19⟩],4⟩
def t4 : Pass := ⟨⟨⟨184,251,79,79,36,43,219⟩,26⟩,[⟨⟨140,191,59,59,27,33,169⟩,14⟩, ⟨⟨109,148,47,47,21,24,124⟩,7⟩],[⟨⟨184,251,79,79,36,43,219⟩,26⟩],5⟩
def t5 : Pass := ⟨⟨⟨182,248,78,78,36,39,239⟩,31⟩,[⟨⟨138,188,58,58,27,29,179⟩,17⟩, ⟨⟨108,147,46,46,21,21,131⟩,9⟩],[⟨⟨182,248,78,78,35,38,233⟩,31⟩],6⟩
def t6 : Pass := ⟨⟨⟨105,143,44,44,20,19,139⟩,10⟩,[⟨⟨101,137,43,43,20,18,132⟩,9⟩, ⟨⟨93,127,40,40,18,17,125⟩,7⟩],[⟨⟨184,251,80,80,36,34,244⟩,37⟩],7⟩
def t7 : Pass := ⟨⟨⟨126,172,53,53,24,21,175⟩,19⟩,[⟨⟨111,152,47,47,22,19,159⟩,14⟩, ⟨⟨102,139,43,43,20,17,143⟩,11⟩],[⟨⟨184,251,78,78,36,31,255⟩,41⟩],9⟩
def t8 : Pass := ⟨⟨⟨120,163,51,51,23,17,179⟩,21⟩,[⟨⟨111,151,46,46,21,16,169⟩,17⟩, ⟨⟨102,139,43,43,19,14,149⟩,14⟩],[⟨⟨183,250,78,78,35,24,249⟩,48⟩],11⟩
def t9 : Pass := ⟨⟨⟨111,152,46,46,20,14,179⟩,20⟩,[⟨⟨103,141,43,43,20,13,167⟩,17⟩, ⟨⟨96,131,40,40,18,12,155⟩,14⟩],[],12⟩
def t10 : Pass := ⟨⟨⟨104,142,43,43,18,12,168⟩,18⟩,[],[],16⟩
def t11 : Pass := ⟨⟨⟨95,130,39,39,18,9,169⟩,18⟩,[],[],19⟩
def t12 : Pass := ⟨⟨⟨86,117,36,36,16,7,159⟩,16⟩,[],[],22⟩
def t13 : Pass := ⟨⟨⟨87,119,36,36,16,6,160⟩,18⟩,[⟨⟨86,117,35,35,16,6,160⟩,17⟩],[],26⟩
def t14 : Pass := ⟨⟨⟨79,108,32,32,14,5,161⟩,15⟩,[⟨⟨76,104,32,32,14,5,158⟩,14⟩],[],33⟩
private theorem h1 : ∀ x ∈ t1.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe0, (List.forall_mem_cons.mpr ⟨probe1, (List.forall_mem_cons.mpr ⟨probe2, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)
private theorem h2 : ∀ x ∈ t2.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe3, (List.forall_mem_cons.mpr ⟨probe4, (List.forall_mem_cons.mpr ⟨probe5, (List.forall_mem_cons.mpr ⟨probe3, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h3 : ∀ x ∈ t3.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe6, (List.forall_mem_cons.mpr ⟨probe7, (List.forall_mem_cons.mpr ⟨probe8, (List.forall_mem_cons.mpr ⟨probe6, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h4 : ∀ x ∈ t4.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe9, (List.forall_mem_cons.mpr ⟨probe10, (List.forall_mem_cons.mpr ⟨probe11, (List.forall_mem_cons.mpr ⟨probe9, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h5 : ∀ x ∈ t5.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe12, (List.forall_mem_cons.mpr ⟨probe13, (List.forall_mem_cons.mpr ⟨probe14, (List.forall_mem_cons.mpr ⟨probe15, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h6 : ∀ x ∈ t6.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe16, (List.forall_mem_cons.mpr ⟨probe17, (List.forall_mem_cons.mpr ⟨probe18, (List.forall_mem_cons.mpr ⟨probe19, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h7 : ∀ x ∈ t7.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe20, (List.forall_mem_cons.mpr ⟨probe21, (List.forall_mem_cons.mpr ⟨probe22, (List.forall_mem_cons.mpr ⟨probe23, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h8 : ∀ x ∈ t8.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe24, (List.forall_mem_cons.mpr ⟨probe25, (List.forall_mem_cons.mpr ⟨probe26, (List.forall_mem_cons.mpr ⟨probe27, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)⟩)
private theorem h9 : ∀ x ∈ t9.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe28, (List.forall_mem_cons.mpr ⟨probe29, (List.forall_mem_cons.mpr ⟨probe30, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)⟩)
private theorem h10 : ∀ x ∈ t10.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe31, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h11 : ∀ x ∈ t11.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe32, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h12 : ∀ x ∈ t12.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe33, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)
private theorem h13 : ∀ x ∈ t13.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe34, (List.forall_mem_cons.mpr ⟨probe35, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)
private theorem h14 : ∀ x ∈ t14.tests, x.ready W :=
  (List.forall_mem_cons.mpr ⟨probe36, (List.forall_mem_cons.mpr ⟨probe37, (show ∀ x ∈ ([] : List Probe), x.ready W from by simp)⟩)⟩)
theorem c14 : Credit W b D 33 0 := .last (by decide +kernel)
private theorem c13 : Credit W b D 26 4300072158000000 := .hop (s := t14) (t := 0) h14 (by decide +kernel) c14
private theorem c12 : Credit W b D 22 7058884675000000 := .hop (s := t13) (t := 4300072158000000) h13 (by decide +kernel) c13
private theorem c11 : Credit W b D 19 9348494153000000 := .hop (s := t12) (t := 7058884675000000) h12 (by decide +kernel) c12
private theorem c10 : Credit W b D 16 11965570286000000 := .hop (s := t11) (t := 9348494153000000) h11 (by decide +kernel) c11
private theorem c9 : Credit W b D 12 16437124964000000 := .hop (s := t10) (t := 11965570286000000) h10 (by decide +kernel) c10
private theorem c8 : Credit W b D 11 17917868307000000 := .hop (s := t9) (t := 16437124964000000) h9 (by decide +kernel) c9
private theorem c7 : Credit W b D 9 21680365024000000 := .hop (s := t8) (t := 17917868307000000) h8 (by decide +kernel) c8
private theorem c6 : Credit W b D 7 26588248455000000 := .hop (s := t7) (t := 21680365024000000) h7 (by decide +kernel) c7
private theorem c5 : Credit W b D 6 29891547370000000 := .hop (s := t6) (t := 26588248455000000) h6 (by decide +kernel) c6
private theorem c4 : Credit W b D 5 36122272320000000 := .hop (s := t5) (t := 29891547370000000) h5 (by decide +kernel) c5
private theorem c3 : Credit W b D 4 44272162582000000 := .hop (s := t4) (t := 36122272320000000) h4 (by decide +kernel) c4
private theorem c2 : Credit W b D 3 55062841064000000 := .hop (s := t3) (t := 44272162582000000) h3 (by decide +kernel) c3
private theorem c1 : Credit W b D 2 71661578355000000 := .hop (s := t2) (t := 55062841064000000) h2 (by decide +kernel) c2
private theorem c0 : Credit W b D 1 112812825868000000 := .hop (s := t1) (t := 71661578355000000) h1 (by decide +kernel) c1
theorem std : Standard W b D 1 112812825868000000 221814659058000000 := by decide +kernel
theorem boxes : Reserve W b D 1 221814659058000000 0 2 D.z.cap.1.1 D.z.cap.1.2.2.2 :=
  Reserve.byW (x₀ := 44)
    (Reserve.free (by decide +kernel))
    (Reserve.byD (x₀ := 136)
      (Reserve.byW (x₀ := 66)
        (Reserve.free (by decide +kernel))
        (Reserve.pay c1 (by decide +kernel) (by decide +kernel)))
      (Reserve.byW (x₀ := 66)
        (Reserve.byD (x₀ := 205)
          (Reserve.free (by decide +kernel))
          (Reserve.byW (x₀ := 55)
            (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
            (Reserve.pay c1 (by decide +kernel) (by decide +kernel))))
        (Reserve.byD (x₀ := 205)
          (Reserve.byD (x₀ := 171)
            (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
            (Reserve.byW (x₀ := 77)
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))))
          (Reserve.byW (x₀ := 77)
            (Reserve.byD (x₀ := 239)
              (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
              (Reserve.byW (x₀ := 72)
                (Reserve.pay c1 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c2 (by decide +kernel) (by decide +kernel))))
            (Reserve.byD (x₀ := 239)
              (Reserve.byW (x₀ := 82)
                (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c2 (by decide +kernel) (by decide +kernel)))
              (Reserve.byW (x₀ := 82)
                (Reserve.pay c2 (by decide +kernel) (by decide +kernel))
                (Reserve.pay c4 (by decide +kernel) (by decide +kernel))))))))
theorem paid : Plane W0 v 45420000000000000 0 0 87 27 :=
  BillBox.done ⟨6,221814659058000000,⟨_,_,c0,std,boxes⟩,by decide +kernel⟩
end Route3
end Bank2341

end Koala7049
