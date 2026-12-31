import ProximityPrize.SubmissionLower.P17MixBaseGroup
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 9200000
set_option maxRecDepth 18000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact.Mix
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census Koala73.Geometry.HalyardP16
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z : ℕ}
  {F G : Form k} {α β : k}
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Quota.quartic
def a0 (d : ℕ) := ([5431270719600, 5151214273660, 4876642369540, 4607681808250, 4344459390800, 4087101918200, 3835736191460, 3590489011590, 3351487179600, 3118857496500, 2892726763300, 2673221781010, 2460469350640, 2250071694825, 2046631157760, 1850274276175, 1661127586800, 1479317626365, 1304970931600, 1138214039235, 979173486000, 827975808625, 684747543840, 549615866575, 422709911360, 304160926965, 194102276400, 92669436915, 0, 0, 0, 0, 0, 0] : List ℕ)[d]?.getD 0
def b0 (d : ℕ) := ([18238782, 17536660, 16837314, 16140246, 15445078, 14751552, 14059530, 13368994, 12680046, 11992908, 11307922, 10625550, 9946374, 9250653, 8558801, 7871751, 7190542, 6516319, 5850333, 5193941, 4548606, 3915905, 3297537, 2695325, 2111228, 1547343, 1005905, 489287, 0, 0, 0, 0, 0, 0] : List ℕ)[d]?.getD 0
def match0 (d : ℕ) : Prop := quartic.subrow 0 (quartic.area 0) d = a0 d ∧ quartic.subrow 0 (quartic.cost 0) d = b0 d
instance (d : ℕ) : Decidable (match0 d) := by unfold match0;infer_instance
private theorem row_0_0 : match0 0 := by decide +kernel
private theorem row_0_1 : match0 1 := by decide +kernel
private theorem row_0_2 : match0 2 := by decide +kernel
private theorem row_0_3 : match0 3 := by decide +kernel
private theorem row_0_4 : match0 4 := by decide +kernel
private theorem row_0_5 : match0 5 := by decide +kernel
private theorem row_0_6 : match0 6 := by decide +kernel
private theorem row_0_7 : match0 7 := by decide +kernel
private theorem row_0_8 : match0 8 := by decide +kernel
private theorem row_0_9 : match0 9 := by decide +kernel
private theorem row_0_10 : match0 10 := by decide +kernel
private theorem row_0_11 : match0 11 := by decide +kernel
private theorem row_0_12 : match0 12 := by decide +kernel
private theorem row_0_13 : match0 13 := by decide +kernel
private theorem row_0_14 : match0 14 := by decide +kernel
private theorem row_0_15 : match0 15 := by decide +kernel
private theorem row_0_16 : match0 16 := by decide +kernel
private theorem row_0_17 : match0 17 := by decide +kernel
private theorem row_0_18 : match0 18 := by decide +kernel
private theorem row_0_19 : match0 19 := by decide +kernel
private theorem row_0_20 : match0 20 := by decide +kernel
private theorem row_0_21 : match0 21 := by decide +kernel
private theorem row_0_22 : match0 22 := by decide +kernel
private theorem row_0_23 : match0 23 := by decide +kernel
private theorem row_0_24 : match0 24 := by decide +kernel
private theorem row_0_25 : match0 25 := by decide +kernel
private theorem row_0_26 : match0 26 := by decide +kernel
private theorem row_0_27 : match0 27 := by decide +kernel
private theorem row_0_28 : match0 28 := by decide +kernel
private theorem row_0_29 : match0 29 := by decide +kernel
private theorem row_0_30 : match0 30 := by decide +kernel
private theorem row_0_31 : match0 31 := by decide +kernel
private theorem row_0_32 : match0 32 := by decide +kernel
private theorem row_0_33 : match0 33 := by decide +kernel
theorem layer0 : quartic.size 0 = 66207120823590 ∧ quartic.bill 0 = 252974432 := by
  have ht (d : ℕ) (hd : d < 34) : match0 d := by
    interval_cases d
    · exact row_0_0
    · exact row_0_1
    · exact row_0_2
    · exact row_0_3
    · exact row_0_4
    · exact row_0_5
    · exact row_0_6
    · exact row_0_7
    · exact row_0_8
    · exact row_0_9
    · exact row_0_10
    · exact row_0_11
    · exact row_0_12
    · exact row_0_13
    · exact row_0_14
    · exact row_0_15
    · exact row_0_16
    · exact row_0_17
    · exact row_0_18
    · exact row_0_19
    · exact row_0_20
    · exact row_0_21
    · exact row_0_22
    · exact row_0_23
    · exact row_0_24
    · exact row_0_25
    · exact row_0_26
    · exact row_0_27
    · exact row_0_28
    · exact row_0_29
    · exact row_0_30
    · exact row_0_31
    · exact row_0_32
    · exact row_0_33
  have hh := tabulate quartic 0 a0 b0 ht
  rw [hh.1,hh.2]
  decide +kernel
end Quota.quartic

end Pine71.Contact.Mix
end
