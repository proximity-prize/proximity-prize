import ProximityPrize.SubmissionLower.Arithmetic86

section MergedSteps93
/-! Sorted endpoint lists encode the consecutive intervals in each
packing assertion. The head and tail certificates use the same slicing. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
namespace Koala6979.Solve12.Tight
noncomputable section
open K1_13 (Shape)
open Proof07 (dot)
def lift93 (f:ℕ → ℕ → Bool) : ℕ → ℕ → List ℕ → Bool
  | i,j,[] => f i j
  | i,j,k::ks => f i k && lift93 f (k+1) j ks

def rocks93 (p:Shape → Bool):Bool:= p ⟨1,0,0⟩ && p ⟨1,2,0⟩ && p ⟨1,3,1⟩

theorem front93 {r v t:Shape} {b i j:ℕ} (ks:List ℕ)
    (test:lift93 (fun a z=>rocks93 (fun q=>decide
      (bound r b z q + (r.j-a)*rate t q ≤ dot v q))) i j ks=true):Front r v t b i j:=by
  induction ks generalizing i with
  | nil =>
    apply front
    simpa only [Three,u0,u1,u2,lift93,rocks93,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using test
  | cons k ks ih =>
    rw [lift93,Bool.and_eq_true] at test
    apply Front.join k _ (ih test.2)
    apply front
    simpa only [Three,u0,u1,u2,rocks93,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using test.1

theorem back93 {r t:Shape} {b i j:ℕ} (ks:List ℕ)
    (test:lift93 (fun a z=>rocks93 (fun q=>decide
      (bound r b z q ≤ a*rate t q))) i j ks=true):Back r t b i j:=by
  induction ks generalizing i with
  | nil =>
    apply back
    simpa only [Three,u0,u1,u2,lift93,rocks93,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using test
  | cons k ks ih =>
    rw [lift93,Bool.and_eq_true] at test
    apply Back.join k _ (ih test.2)
    apply back
    simpa only [Three,u0,u1,u2,rocks93,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using test.1
end
end Koala6979.Solve12.Tight

end MergedSteps93

section MergedQuota88_120_51
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Tight
noncomputable section
open K1_13 (Shape InBox)
open Proof07 (dot)
variable {a:Shape}
def vQ120_51:Shape:= ⟨467132894600592844800,2498946752801797401600,20649093414830208000⟩
def rootQ120_51:Shape:= ⟨120,51,16⟩
def tQ120_51all:Shape:= ⟨7283271743154611200,83043402175083571200,129352727832264576000⟩
theorem fQ120_51all:Front rootQ120_51 vQ120_51 tQ120_51all 90 2 13:=
front93 [] (by decide +kernel)
theorem gQ120_51all:Back rootQ120_51 tQ120_51all 76 2 38:=
back93 [4,6,11,16,20,25,29,32,34,35,36] (by decide +kernel)
def tQ120_51alh:Shape:= ⟨7283271743154611200,102457583008005888000,159437289478913971200⟩
theorem fQ120_51alh:Front rootQ120_51 vQ120_51 tQ120_51alh 90 14 25:=
front93 [16,19] (by decide +kernel)
theorem gQ120_51alh:Back rootQ120_51 tQ120_51alh 94 2 37:=
back93 [4,6,10,13,15,19,24,28,31,33,35] (by decide +kernel)
def tQ120_51ahl:Shape:= ⟨4896072602344204800,121871763840928204800,189521851125563366400⟩
theorem fQ120_51ahl:Front rootQ120_51 vQ120_51 tQ120_51ahl 90 26 37:=
front93 [26,27,28,31,34] (by decide +kernel)
theorem gQ120_51ahl:Back rootQ120_51 tQ120_51ahl 112 2 25:=
back93 [4,7,10,13,16,19,22,23,24] (by decide +kernel)
def tQ120_51ahhl:Shape:= ⟨2509788390551731200,129421723053731328000,201221402877038131200⟩
theorem fQ120_51ahhl:Front rootQ120_51 vQ120_51 tQ120_51ahhl 90 38 43:=
front93 [] (by decide +kernel)
theorem gQ120_51ahhl:Back rootQ120_51 tQ120_51ahhl 119 2 13:=
back93 [4,7,10,11,12] (by decide +kernel)
def tQ120_51ahhhl:Shape:= ⟨1318704874945843200,129421723053731328000,201221402877038131200⟩
theorem fQ120_51ahhhl:Front rootQ120_51 vQ120_51 tQ120_51ahhhl 90 44 46:=
front93 [] (by decide +kernel)
theorem gQ120_51ahhhl:Back rootQ120_51 tQ120_51ahhhl 119 2 7:=
back93 [4,5,6] (by decide +kernel)
def tQ120_51ahhhh:Shape:= ⟨979771007352268800,129421723053731328000,201221402877038131200⟩
theorem fQ120_51ahhhh:Front rootQ120_51 vQ120_51 tQ120_51ahhhh 90 47 49:=
front93 [47,48] (by decide +kernel)
theorem gQ120_51ahhhh:Back rootQ120_51 tQ120_51ahhhh 119 2 4:=
back93 [] (by decide +kernel)
def tQ120_51bll:Shape:= ⟨9073831211340554240,55416707380753162240,78781444695514859520⟩
theorem fQ120_51bll:Front rootQ120_51 vQ120_51 tQ120_51bll 119 2 13:=
front93 [7] (by decide +kernel)
theorem gQ120_51bll:Back rootQ120_51 tQ120_51bll 29 2 47:=
back93 [4,7,13,24,30,36,39,42,44,45] (by decide +kernel)
def tQ120_51blh:Shape:= ⟨7283271743154611200,44741824215101388800,63688024633790284800⟩
theorem fQ120_51blh:Front rootQ120_51 vQ120_51 tQ120_51blh 119 14 25:=
front93 [] (by decide +kernel)
theorem gQ120_51blh:Back rootQ120_51 tQ120_51blh 29 2 37:=
back93 [4,6,10,15,19,24,28,31,33,35] (by decide +kernel)
def tQ120_51bhl:Shape:= ⟨4896072602344204800,32350818889119744000,50798594643791155200⟩
theorem fQ120_51bhl:Front rootQ120_51 vQ120_51 tQ120_51bhl 119 26 37:=
front93 [] (by decide +kernel)
theorem gQ120_51bhl:Back rootQ120_51 tQ120_51bhl 29 2 25:=
back93 [4,7,10,13,16,19,22,23,24] (by decide +kernel)
def tQ120_51bhhl:Shape:= ⟨2509788390551731200,32350818889119744000,50798594643791155200⟩
theorem fQ120_51bhhl:Front rootQ120_51 vQ120_51 tQ120_51bhhl 119 38 43:=
front93 [] (by decide +kernel)
theorem gQ120_51bhhl:Back rootQ120_51 tQ120_51bhhl 29 2 13:=
back93 [4,7,10,11,12] (by decide +kernel)
def tQ120_51bhhhl:Shape:= ⟨1318704874945843200,32350818889119744000,50798594643791155200⟩
theorem fQ120_51bhhhl:Front rootQ120_51 vQ120_51 tQ120_51bhhhl 119 44 46:=
front93 [] (by decide +kernel)
theorem gQ120_51bhhhl:Back rootQ120_51 tQ120_51bhhhl 29 2 7:=
back93 [4,5,6] (by decide +kernel)
def tQ120_51bhhhhll:Shape:= ⟨979771007352268800,32350818889119744000,50798594643791155200⟩
theorem fQ120_51bhhhhll:Front rootQ120_51 vQ120_51 tQ120_51bhhhhll 119 47 47:=
front93 [] (by decide +kernel)
theorem gQ120_51bhhhhll:Back rootQ120_51 tQ120_51bhhhhll 29 2 4:=
back93 [] (by decide +kernel)
def tQ120_51bhhhhlha:Shape:= ⟨979771007352268800,32350818889119744000,50798594643791155200⟩
theorem fQ120_51bhhhhlha:Front rootQ120_51 vQ120_51 tQ120_51bhhhhlha 105 48 48:=
front93 [] (by decide +kernel)
theorem gQ120_51bhhhhlha:Back rootQ120_51 tQ120_51bhhhhlha 29 2 3:=
back93 [] (by decide +kernel)
def tQ120_51bhhhhlhba:Shape:= ⟨979771007352268800,16172334861684480000,25728126604916659200⟩
theorem fQ120_51bhhhhlhba:Front rootQ120_51 vQ120_51 tQ120_51bhhhhlhba 112 48 48:=
front93 [] (by decide +kernel)
theorem gQ120_51bhhhhlhba:Back rootQ120_51 tQ120_51bhhhhlhba 14 2 3:=
back93 [] (by decide +kernel)
def tQ120_51bhhhhlhbb:Shape:= ⟨979771007352268800,8622375648881356800,14028574853441894400⟩
theorem fQ120_51bhhhhlhbb:Front rootQ120_51 vQ120_51 tQ120_51bhhhhlhbb 119 48 48:=
front93 [] (by decide +kernel)
theorem gQ120_51bhhhhlhbb:Back rootQ120_51 tQ120_51bhhhhlhbb 7 2 3:=
back93 [] (by decide +kernel)
def tQ120_51bhhhhha:Shape:= ⟨979771007352268800,32350818889119744000,50798594643791155200⟩
theorem fQ120_51bhhhhha:Front rootQ120_51 vQ120_51 tQ120_51bhhhhha 105 49 49:=
front93 [] (by decide +kernel)
theorem gQ120_51bhhhhha:Back rootQ120_51 tQ120_51bhhhhha 29 2 2:=
back93 [] (by decide +kernel)
def tQ120_51bhhhhhb:Shape:= ⟨979771007352268800,16172334861684480000,25728126604916659200⟩
theorem fQ120_51bhhhhhb:Front rootQ120_51 vQ120_51 tQ120_51bhhhhhb 119 49 49:=
front93 [] (by decide +kernel)
theorem gQ120_51bhhhhhb:Back rootQ120_51 tQ120_51bhhhhhb 14 2 2:=
back93 [] (by decide +kernel)
theorem checkQ120_51 (ha:Ray a):PairCheck rootQ120_51 vQ120_51 a:=by
  intro x hx
  constructor
  · have test:Three (fun z => bound rootQ120_51 120 51 z ≤ dot vQ120_51 z):=by
      unfold Three
      decide +kernel
    exact first test hx.1.1 hx.1.2.1 ha
  intro y hy hb hj hle
  change x.b + y.b ≤ 120 at hb
  change x.j + y.j ≤ 51 at hj
  have hx1:=hx.2.1
  have hx2:=hx.2.2.1
  have hy1:=hy.2.1
  have hy2:=hy.2.2.1
  have hy3:=hy.2.2.2.1
  have hy4:=hy.2.2.2.2
  by_cases h:x.b ≤ 90
  · by_cases hQ120_51a :x.j ≤ 25
    · by_cases hQ120_51al :x.j ≤ 13
      · exact pair fQ120_51all gQ120_51all hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fQ120_51alh gQ120_51alh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hQ120_51ah :x.j ≤ 37
      · exact pair fQ120_51ahl gQ120_51ahl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hQ120_51ahh :x.j ≤ 43
        · exact pair fQ120_51ahhl gQ120_51ahhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hQ120_51ahhh :x.j ≤ 46
          · exact pair fQ120_51ahhhl gQ120_51ahhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · exact pair fQ120_51ahhhh gQ120_51ahhhh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hQ120_51b :x.j ≤ 25
    · by_cases hQ120_51bl :x.j ≤ 13
      · exact pair fQ120_51bll gQ120_51bll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact pair fQ120_51blh gQ120_51blh hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
    · by_cases hQ120_51bh :x.j ≤ 37
      · exact pair fQ120_51bhl gQ120_51bhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
      · by_cases hQ120_51bhh :x.j ≤ 43
        · exact pair fQ120_51bhhl gQ120_51bhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
        · by_cases hQ120_51bhhh :x.j ≤ 46
          · exact pair fQ120_51bhhhl gQ120_51bhhhl hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
          · by_cases hQ120_51bhhhh :x.j ≤ 48
            · by_cases hQ120_51bhhhhl :x.j ≤ 47
              · exact pair fQ120_51bhhhhll gQ120_51bhhhhll hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · by_cases hQ120_51bhhhhlh :x.b ≤ 105
                · exact pair fQ120_51bhhhhlha gQ120_51bhhhhlha hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                · by_cases hQ120_51bhhhhlhb :x.b ≤ 112
                  · exact pair fQ120_51bhhhhlhba gQ120_51bhhhhlhba hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
                  · exact pair fQ120_51bhhhhlhbb gQ120_51bhhhhlhbb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
            · by_cases hQ120_51bhhhhh :x.b ≤ 105
              · exact pair fQ120_51bhhhhha gQ120_51bhhhhha hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)
              · exact pair fQ120_51bhhhhhb gQ120_51bhhhhhb hx hy ha (by omega) (by omega) (by omega) (by omega) (by omega)

theorem packQ120_51:Packing rootQ120_51 vQ120_51:=
  fun {_} h => checkQ120_51 h
end
end Koala6979.Solve12.Tight

end MergedQuota88_120_51
