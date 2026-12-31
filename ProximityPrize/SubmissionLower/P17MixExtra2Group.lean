import ProximityPrize.SubmissionLower.P17MixBaseGroup
import ProximityPrize.SubmissionLower.P17MixQuartic1Group

section PartP16MixExtra2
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

namespace Quota.extra
def a2 (d : ℕ) := ([156713470400, 135602292760, 115955565600, 97438747900, 80514242900, 64837446560, 50462160900, 37442187940, 25831329700, 15683499960, 7053943760, 0, 0] : List ℕ)[d]?.getD 0
def b2 (d : ℕ) := ([531750, 476143, 422198, 368339, 316504, 265292, 215084, 166367, 119734, 75886, 35651, 0, 0] : List ℕ)[d]?.getD 0
def match2 (d : ℕ) : Prop := extra.subrow 2 (extra.area 2) d = a2 d ∧ extra.subrow 2 (extra.cost 2) d = b2 d
instance (d : ℕ) : Decidable (match2 d) := by unfold match2;infer_instance
private theorem row_2_0 : match2 0 := by decide +kernel
private theorem row_2_1 : match2 1 := by decide +kernel
private theorem row_2_2 : match2 2 := by decide +kernel
private theorem row_2_3 : match2 3 := by decide +kernel
private theorem row_2_4 : match2 4 := by decide +kernel
private theorem row_2_5 : match2 5 := by decide +kernel
private theorem row_2_6 : match2 6 := by decide +kernel
private theorem row_2_7 : match2 7 := by decide +kernel
private theorem row_2_8 : match2 8 := by decide +kernel
private theorem row_2_9 : match2 9 := by decide +kernel
private theorem row_2_10 : match2 10 := by decide +kernel
private theorem row_2_11 : match2 11 := by decide +kernel
private theorem row_2_12 : match2 12 := by decide +kernel
theorem layer2 : extra.size 2 = 787534888380 ∧ extra.bill 2 = 2992948 := by
  have ht (d : ℕ) (hd : d < 13) : match2 d := by
    interval_cases d
    · exact row_2_0
    · exact row_2_1
    · exact row_2_2
    · exact row_2_3
    · exact row_2_4
    · exact row_2_5
    · exact row_2_6
    · exact row_2_7
    · exact row_2_8
    · exact row_2_9
    · exact row_2_10
    · exact row_2_11
    · exact row_2_12
  have hh := tabulate extra 2 a2 b2 ht
  rw [hh.1,hh.2]
  decide +kernel
end Quota.extra

end Pine71.Contact.Mix
end
end PartP16MixExtra2

section PartP16MixExtra3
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

namespace Quota.extra
def a3 (d : ℕ) := ([130096265920, 110509765020, 92489799000, 75691631680, 60588125740, 46824349840, 34454106000, 23531196240, 14110001760, 6246804340, 0, 0] : List ℕ)[d]?.getD 0
def b3 (d : ℕ) := ([443057, 390284, 339346, 288795, 240744, 193909, 148809, 106069, 66421, 30729, 0, 0] : List ℕ)[d]?.getD 0
def match3 (d : ℕ) : Prop := extra.subrow 3 (extra.area 3) d = a3 d ∧ extra.subrow 3 (extra.cost 3) d = b3 d
instance (d : ℕ) : Decidable (match3 d) := by unfold match3;infer_instance
private theorem row_3_0 : match3 0 := by decide +kernel
private theorem row_3_1 : match3 1 := by decide +kernel
private theorem row_3_2 : match3 2 := by decide +kernel
private theorem row_3_3 : match3 3 := by decide +kernel
private theorem row_3_4 : match3 4 := by decide +kernel
private theorem row_3_5 : match3 5 := by decide +kernel
private theorem row_3_6 : match3 6 := by decide +kernel
private theorem row_3_7 : match3 7 := by decide +kernel
private theorem row_3_8 : match3 8 := by decide +kernel
private theorem row_3_9 : match3 9 := by decide +kernel
private theorem row_3_10 : match3 10 := by decide +kernel
private theorem row_3_11 : match3 11 := by decide +kernel
theorem layer3 : extra.size 3 = 594542045540 ∧ extra.bill 3 = 2248163 := by
  have ht (d : ℕ) (hd : d < 12) : match3 d := by
    interval_cases d
    · exact row_3_0
    · exact row_3_1
    · exact row_3_2
    · exact row_3_3
    · exact row_3_4
    · exact row_3_5
    · exact row_3_6
    · exact row_3_7
    · exact row_3_8
    · exact row_3_9
    · exact row_3_10
    · exact row_3_11
  have hh := tabulate extra 3 a3 b3 ht
  rw [hh.1,hh.2]
  decide +kernel
end Quota.extra

end Pine71.Contact.Mix
end
end PartP16MixExtra3

section PartP16MixExtra4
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

namespace Quota.extra
def a4 (d : ℕ) := ([105307612860, 87394874840, 71150888240, 56220589580, 43087433120, 31386028080, 21170288240, 12495458640, 5418878180, 0, 0] : List ℕ)[d]?.getD 0
def b4 (d : ℕ) := ([361177, 311417, 263831, 217093, 173497, 131870, 92869, 57264, 25960, 0, 0] : List ℕ)[d]?.getD 0
def match4 (d : ℕ) : Prop := extra.subrow 4 (extra.area 4) d = a4 d ∧ extra.subrow 4 (extra.cost 4) d = b4 d
instance (d : ℕ) : Decidable (match4 d) := by unfold match4;infer_instance
private theorem row_4_0 : match4 0 := by decide +kernel
private theorem row_4_1 : match4 1 := by decide +kernel
private theorem row_4_2 : match4 2 := by decide +kernel
private theorem row_4_3 : match4 3 := by decide +kernel
private theorem row_4_4 : match4 4 := by decide +kernel
private theorem row_4_5 : match4 5 := by decide +kernel
private theorem row_4_6 : match4 6 := by decide +kernel
private theorem row_4_7 : match4 7 := by decide +kernel
private theorem row_4_8 : match4 8 := by decide +kernel
private theorem row_4_9 : match4 9 := by decide +kernel
private theorem row_4_10 : match4 10 := by decide +kernel
theorem layer4 : extra.size 4 = 433632051780 ∧ extra.bill 4 = 1634978 := by
  have ht (d : ℕ) (hd : d < 11) : match4 d := by
    interval_cases d
    · exact row_4_0
    · exact row_4_1
    · exact row_4_2
    · exact row_4_3
    · exact row_4_4
    · exact row_4_5
    · exact row_4_6
    · exact row_4_7
    · exact row_4_8
    · exact row_4_9
    · exact row_4_10
  have hh := tabulate extra 4 a4 b4 ht
  rw [hh.1,hh.2]
  decide +kernel
end Quota.extra

end Pine71.Contact.Mix
end
end PartP16MixExtra4

section PartP16MixExtra5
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

namespace Quota.extra
def a5 (d : ℕ) := ([82572263620, 66482374620, 52163585720, 39250374000, 28236917440, 18747812860, 10839342040, 4569901000, 0] : List ℕ)[d]?.getD 0
def b5 (d : ℕ) := ([286168, 239770, 196053, 153807, 115513, 80104, 48395, 21334, 0] : List ℕ)[d]?.getD 0
def match5 (d : ℕ) : Prop := extra.subrow 5 (extra.area 5) d = a5 d ∧ extra.subrow 5 (extra.cost 5) d = b5 d
instance (d : ℕ) : Decidable (match5 d) := by unfold match5;infer_instance
private theorem row_5_0 : match5 0 := by decide +kernel
private theorem row_5_1 : match5 1 := by decide +kernel
private theorem row_5_2 : match5 2 := by decide +kernel
private theorem row_5_3 : match5 3 := by decide +kernel
private theorem row_5_4 : match5 4 := by decide +kernel
private theorem row_5_5 : match5 5 := by decide +kernel
private theorem row_5_6 : match5 6 := by decide +kernel
private theorem row_5_7 : match5 7 := by decide +kernel
private theorem row_5_8 : match5 8 := by decide +kernel
theorem layer5 : extra.size 5 = 302862571300 ∧ extra.bill 5 = 1141144 := by
  have ht (d : ℕ) (hd : d < 9) : match5 d := by
    interval_cases d
    · exact row_5_0
    · exact row_5_1
    · exact row_5_2
    · exact row_5_3
    · exact row_5_4
    · exact row_5_5
    · exact row_5_6
    · exact row_5_7
    · exact row_5_8
  have hh := tabulate extra 5 a5 b5 ht
  rw [hh.1,hh.2]
  decide +kernel
end Quota.extra

end Pine71.Contact.Mix
end
end PartP16MixExtra5

section PartP16MixExtra6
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

namespace Quota.extra
def a6 (d : ℕ) := ([62114838460, 47996884620, 35752511700, 25005716960, 16262977260, 9141123400, 3699608520, 0] : List ℕ)[d]?.getD 0
def b6 (d : ℕ) := ([218209, 175716, 136577, 99692, 67742, 39794, 16841, 0] : List ℕ)[d]?.getD 0
def match6 (d : ℕ) : Prop := extra.subrow 6 (extra.area 6) d = a6 d ∧ extra.subrow 6 (extra.cost 6) d = b6 d
instance (d : ℕ) : Decidable (match6 d) := by unfold match6;infer_instance
private theorem row_6_0 : match6 0 := by decide +kernel
private theorem row_6_1 : match6 1 := by decide +kernel
private theorem row_6_2 : match6 2 := by decide +kernel
private theorem row_6_3 : match6 3 := by decide +kernel
private theorem row_6_4 : match6 4 := by decide +kernel
private theorem row_6_5 : match6 5 := by decide +kernel
private theorem row_6_6 : match6 6 := by decide +kernel
private theorem row_6_7 : match6 7 := by decide +kernel
theorem layer6 : extra.size 6 = 199973660920 ∧ extra.bill 6 = 754571 := by
  have ht (d : ℕ) (hd : d < 8) : match6 d := by
    interval_cases d
    · exact row_6_0
    · exact row_6_1
    · exact row_6_2
    · exact row_6_3
    · exact row_6_4
    · exact row_6_5
    · exact row_6_6
    · exact row_6_7
  have hh := tabulate extra 6 a6 b6 ht
  rw [hh.1,hh.2]
  decide +kernel
end Quota.extra

end Pine71.Contact.Mix
end
end PartP16MixExtra6

section PartP16MixExtra7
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

namespace Quota.extra
def a7 (d : ℕ) := ([44159825500, 32162892960, 22142733480, 13714988600, 7400274160, 2807736460, 0] : List ℕ)[d]?.getD 0
def b7 (d : ℕ) := ([157749, 119879, 86205, 55751, 31441, 12471, 0] : List ℕ)[d]?.getD 0
def match7 (d : ℕ) : Prop := extra.subrow 7 (extra.area 7) d = a7 d ∧ extra.subrow 7 (extra.cost 7) d = b7 d
instance (d : ℕ) : Decidable (match7 d) := by unfold match7;infer_instance
private theorem row_7_0 : match7 0 := by decide +kernel
private theorem row_7_1 : match7 1 := by decide +kernel
private theorem row_7_2 : match7 2 := by decide +kernel
private theorem row_7_3 : match7 3 := by decide +kernel
private theorem row_7_4 : match7 4 := by decide +kernel
private theorem row_7_5 : match7 5 := by decide +kernel
private theorem row_7_6 : match7 6 := by decide +kernel
theorem layer7 : extra.size 7 = 122388451160 ∧ extra.bill 7 = 463496 := by
  have ht (d : ℕ) (hd : d < 7) : match7 d := by
    interval_cases d
    · exact row_7_0
    · exact row_7_1
    · exact row_7_2
    · exact row_7_3
    · exact row_7_4
    · exact row_7_5
    · exact row_7_6
  have hh := tabulate extra 7 a7 b7 ht
  rw [hh.1,hh.2]
  decide +kernel
end Quota.extra

end Pine71.Contact.Mix
end
end PartP16MixExtra7

section PartP16MixExtra8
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

namespace Quota.extra
def a8 (d : ℕ) := ([28931692480, 19206533920, 11565406000, 5616265760, 1894020540] : List ℕ)[d]?.getD 0
def b8 (d : ℕ) := ([105410, 73077, 45989, 23314, 8214] : List ℕ)[d]?.getD 0
def match8 (d : ℕ) : Prop := extra.subrow 8 (extra.area 8) d = a8 d ∧ extra.subrow 8 (extra.cost 8) d = b8 d
instance (d : ℕ) : Decidable (match8 d) := by unfold match8;infer_instance
private theorem row_8_0 : match8 0 := by decide +kernel
private theorem row_8_1 : match8 1 := by decide +kernel
private theorem row_8_2 : match8 2 := by decide +kernel
private theorem row_8_3 : match8 3 := by decide +kernel
private theorem row_8_4 : match8 4 := by decide +kernel
theorem layer8 : extra.size 8 = 67213918700 ∧ extra.bill 8 = 256004 := by
  have ht (d : ℕ) (hd : d < 5) : match8 d := by
    interval_cases d
    · exact row_8_0
    · exact row_8_1
    · exact row_8_2
    · exact row_8_3
    · exact row_8_4
  have hh := tabulate extra 8 a8 b8 ht
  rw [hh.1,hh.2]
  decide +kernel
end Quota.extra

end Pine71.Contact.Mix
end
end PartP16MixExtra8

section PartP16MixExtra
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

namespace Quota.extra
theorem surplus : 262144*(∑ i ∈ range 9,extra.bill i) < ∑ i ∈ range 9,extra.size i := by
  simp only [sum_range_succ,sum_range_zero,layer0.1,layer0.2,layer1.1,layer1.2,layer2.1,layer2.2,layer3.1,layer3.2,layer4.1,layer4.2,layer5.1,layer5.2,layer6.1,layer6.2,layer7.1,layer7.2,layer8.1,layer8.2]
  decide
end Quota.extra

end Pine71.Contact.Mix
end
end PartP16MixExtra

section PartP16QuinticPick
set_option linter.all false
set_option Elab.async false

section UnitQuinticProof
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact.JointSeed.Quintic
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census Koala73.Geometry.HalyardP16
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a b c d e f h i j l m n p q r t u v w z : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


open ProximityPrize.Benchmark Koala73.Protocol Fourth
variable {fam : Family} {ρ : K →+* k} {z : K}
variable {P : Polynomial k} {V : Fin 9 → Form k}
variable [CharP k 2130706433]

def deg (i : ℕ) := 97-i
def wt (i : ℕ) := 46-4*i
def ceiling (i : ℕ) := 72*178305-i*132140

def evaluate (P : Polynomial k) (V : Fin 9 → Form k) :=
  ∑ i : Fin 9, (-Fourth.last P)^i.val * 24^(8-i.val) * eval (state P) (V i)

theorem read_five (hp : P.eval α = β)
    (hF : ∀ y : Form k, lineX α^72 ∣ ∑ i : Fin 9,
       (xx 3+lineX α*y)^i.val*tube α β (V i)) :
    localX α^72 ∣ evaluate P V := by
  subst β
  obtain ⟨y,h₁,h₂,h₃,h₄⟩ :=
    (state_moves α P).output (six_unit (RingHom.id (Polynomial k)))
  have ht (U : Form k) : eval y (tube α (P.eval α) U) = eval (state P) U := by
    induction U using MvPolynomial.induction_on with
    | C p => rw [tube_C,eval_C,eval_C]
    | add U V h k => rw [map_add,map_add,map_add,h,k]
    | mul_X U i ih =>
      rw [map_mul,map_mul,map_mul,ih,tube_X,eval_X]
      congr 1
      fin_cases i <;> simp [lead,lineX,eval_C,eval_X,h₁,h₂,h₃,h₄]
  have h := higher α P
  rw [defect,h₁,h₂,h₃,h₄,show localX α^5=localX α^4*localX α by ring] at h
  have he : localX α ∣ 24*y 3 + Fourth.last P := by
    apply (mul_dvd_mul_iff_left (pow_ne_zero 4 (show localX α ≠ 0 from Polynomial.X_sub_C_ne_zero α))).mp
    convert h using 1
    ring
  obtain ⟨z,hz⟩ := he
  let w := Polynomial.C (24:k)⁻¹
  have hn : (24:k) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using (CharP.cast_eq_zero_iff k 2130706433 24).not.mpr (by decide)
  have hw : 24*w=1 := by
    rw [show w = Polynomial.C (24:k)⁻¹ by rfl,←map_ofNat (Polynomial.C (R:=k)),←map_mul,
      mul_inv_cancel₀ hn,map_one]
  let r := -(w*z)
  have hs : -(Fourth.last P) = 24 * (y 3 + localX α*r) := by
    change -Fourth.last P = 24 * (y 3 + localX α * -(w*z))
    calc
      _ = 24*y 3 - localX α*z := by rw [←hz];ring
      _ = 24*y 3 - localX α*(24*w)*z := by rw [hw,mul_one]
      _ = _ := by ring
  have hy := map_dvd (eval y) (hF (cc r))
  rw [map_pow,lineX,eval_C,map_sum] at hy
  convert dvd_mul_of_dvd_right hy ((24:Polynomial k)^8) using 1
  unfold evaluate
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [hs,map_mul,map_pow,map_add,eval_X,map_mul,eval_C,eval_C,ht,mul_pow]
  conv_rhs => lhs;rw [show 8=i.val+(8-i.val) by omega,pow_add]
  ring

theorem vanishing (ρ : K →+* k) (fam : Family) (fit : Fits fam 132140)
    (hV : ∀ i : Fin 9,altitude 132140 (V i) < ceiling i)
    (h : ∀ a (y : Form k), lineX (grid ρ a)^72 ∣ ∑ i : Fin 9,
        (xx 3+lineX (grid ρ a)*y)^i.val * tube (grid ρ a) (word ρ fam a) (V i))
    {z : K} (hz : z ∈ fam.labels) : evaluate ((fam.g z).map ρ) V = 0 := by
  let P := (fam.g z).map ρ
  have hd : P.natDegree ≤ 132140 := (Polynomial.natDegree_map_le ..).trans (fit z hz)
  have he : (-(Fourth.last P)).natDegree ≤ 132140 := by
    rw [Polynomial.natDegree_neg]
    exact (Polynomial.natDegree_derivative_le ..).trans ((Nat.sub_le ..).trans (state_deg hd 3))
  by_contra ht
  obtain ⟨s,hs,hq⟩ := chosen ρ fam hz
  have hb := roots_bound (J:=s) (μ:=fun _ => 72) (grid_inj ρ) ht
    (fun i hi => read_five (hq i hi) (h i))
  rw [sum_const,hs,smul_eq_mul] at hb
  have ha : (evaluate P V).natDegree ≤ 72*178305-1 := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i _
    have h₀ : (24:Polynomial k).natDegree ≤ 0 := by
      rw [←map_ofNat (Polynomial.C (R:=k)),Polynomial.natDegree_C]
    refine Polynomial.natDegree_mul_le.trans ((Nat.add_le_add (Polynomial.natDegree_mul_le.trans
      (Nat.add_le_add (Polynomial.natDegree_pow_le_of_le i.val he)
        (Polynomial.natDegree_pow_le_of_le (8-i.val) h₀))) (read_degree hd (V i))).trans ?_)
    have hi := hV i
    unfold ceiling at hi
    omega
  exact absurd (hb.trans ha) (by decide)

structure Result (ρ : K →+* k) (fam : Family) (V : Fin 9 → Form k) : Prop where
  live : ∃ i,V i ≠ 0
  bounds : ∀ i : Fin 9, (V i).totalDegree ≤ deg i ∧ Raw.index (V i) ≤ wt i
  heights : ∀ i : Fin 9, altitude 132140 (V i) < ceiling i
  hits : ∀ z ∈ fam.labels, evaluate ((fam.g z).map ρ) V = 0

theorem exists_equation (ρ : K →+* k) (fam : Family) (fit : Fits fam 132140) :
    ∃ V, Result ρ fam V := by
  obtain ⟨V,hV,ne,hit⟩ := Mix.Quota.interpolate (T:=Mix.Quota.extra) (grid ρ) (word ρ fam) IRSProfile.card_index Mix.Quota.extra.surplus
  have hc (i : Fin 9) : 0 < ceiling i := by unfold ceiling;omega
  have hv (i : Fin 9) := (physical_iff (show 0 < Mix.Quota.extra.ceiling i.val from hc i)).mp (Mix.Quota.collect_physical (T:=Mix.Quota.extra) (i:=i.val) (x:=V i) (hV i))
  have heights (i : Fin 9) := (hv i).2
  refine ⟨V,ne,?_,heights,fun _ hz => vanishing ρ fam fit heights hit hz⟩
  intro i
  have hw : 12-i.val ≤ wt i := by unfold wt;omega
  exact full_box.mp (box_mono le_rfl le_rfl hw (hv i).1)

end Pine71.Contact.JointSeed.Quintic
end
end UnitQuinticProof
end PartP16QuinticPick
