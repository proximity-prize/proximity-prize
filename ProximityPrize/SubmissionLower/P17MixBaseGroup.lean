import ProximityPrize.SubmissionLower.P16FourthTickets
import ProximityPrize.SubmissionLower.P16Arc021
import ProximityPrize.SubmissionLower.P16JointBridge

section PartP16MixBase
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3600000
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

abbrev Stream (k : Type) [Field k] := Form k → Form k

def peak (α : k) : Stream k := fun y => xx 3 + lineX α*y

def atom (α : k) (i h a b c d : ℕ) : Stream k :=
  fun y => peak α y ^ i * (unitJet α).raw h a b c d

theorem atom_mul (α : k) (i h a b c d j r e f g l : ℕ) :
    atom α i h a b c d * atom α j r e f g l =
      atom α (i+j) (h+r) (a+e) (b+f) (c+g) (d+l) := by
  ext1 y
  rw [Pi.mul_apply,atom,atom,atom,pow_add,mul_mul_mul_comm,Jet.raw_mul]

/-- At each power of the fourth derivative, control the degree, the number
of derivative factors, and four weighted sums of their exponents. -/
inductive Pack (α : k) (q g w l p r n : ℕ) : Stream k → Prop where
  | base (i h a b c d : ℕ) (hq : i+a+b+c+d ≤ q) (hg : i+b+c+d ≤ g)
      (hw : 4*i+b+2*c+3*d ≤ w) (hl : i+d ≤ l) (hp : i+c+d ≤ p)
      (hr : 2*i+c+2*d ≤ r) (hn : i < n) :
      Pack α q g w l p r n (atom α i h a b c d)
  | zero : Pack α q g w l p r n 0
  | add {x y : Stream k} : Pack α q g w l p r n x → Pack α q g w l p r n y → Pack α q g w l p r n (x+y)
  | sub {x y : Stream k} : Pack α q g w l p r n x → Pack α q g w l p r n y → Pack α q g w l p r n (x-y)

variable {q' g g' w' l' p' r' n' : ℕ} {x y : Stream k}

theorem Pack.mono (hx : Pack α q g w l p r n x)
    (hq : q ≤ q') (hg : g ≤ g') (hw : w ≤ w') (hl : l ≤ l') (hp : p ≤ p')
    (hr : r ≤ r') (hn : n ≤ n') : Pack α q' g' w' l' p' r' n' x := by
  induction hx with
  | base => exact .base _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  | zero => exact .zero
  | add _ _ h₁ h₂ => exact .add h₁ h₂
  | sub _ _ h₁ h₂ => exact .sub h₁ h₂

theorem Pack.mul (hx : Pack α q g w l p r n x) (hy : Pack α q' g' w' l' p' r' n' y) :
    Pack α (q+q') (g+g') (w+w') (l+l') (p+p') (r+r') (n+n'-1) (x*y) := by
  induction hx with
  | zero => rw [zero_mul];exact .zero
  | add _ _ h₁ h₂ => rw [add_mul];exact .add h₁ h₂
  | sub _ _ h₁ h₂ => rw [sub_mul];exact .sub h₁ h₂
  | base =>
    induction hy with
    | zero => rw [mul_zero];exact .zero
    | add _ _ h₁ h₂ => rw [mul_add];exact .add h₁ h₂
    | sub _ _ h₁ h₂ => rw [mul_sub];exact .sub h₁ h₂
    | base =>
      rw [atom_mul]
      exact .base _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

def Lift (α : k) (i z : ℕ) : Prop :=
  ∃ x : Stream k, (∀ y, lineX α^(5*i) ∣ x y) ∧
    Pack α (i+z) (i+z) (4*i) i (i+(z-2*i)) (2*i) i
      (atom α i (4*i-z) z 0 0 0 - x)

theorem lift_0 (α : k) : Lift α 1 0 := by
  let v : Stream k := 0 + atom α 0 0 1 0 0 0 - atom α 0 1 0 1 0 0 + atom α 0 2 0 0 1 0 - atom α 0 3 0 0 0 1
  refine ⟨atom α 1 (4-0) 0 0 0 0 - v,?_,?_⟩
  · intro y
    refine ⟨0 + 1*y^1,?_⟩
    simp only [v,Pi.sub_apply,Pi.add_apply,Pi.zero_apply,atom,peak,unitJet,Jet.raw,lead]
    ring
  rw [show 4*1-0 = 4-0 by decide,sub_sub_cancel]
  exact .sub (.add (.sub (.add (.zero) (.base 0 0 1 0 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 0 1 0 1 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 0 2 0 0 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 0 3 0 0 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

theorem lift_1 (α : k) : Lift α 1 1 := by
  let v : Stream k := 0 + atom α 0 0 1 1 0 0 - atom α 0 1 0 2 0 0 + atom α 0 2 0 1 1 0 - atom α 0 3 0 1 0 1
  refine ⟨atom α 1 (4-1) 1 0 0 0 - v,?_,?_⟩
  · intro y
    refine ⟨0 + 1*xx 1^1*xx 3^1 + 1*xx 0^1*y^1 + 1*lineX α^1*xx 2^1*xx 3^1 + 1*lineX α^1*xx 1^1*y^1 + 1*lineX α^2*xx 3^2 + 1*lineX α^2*xx 2^1*y^1 + 1*lineX α^3*xx 3^1*y^1,?_⟩
    simp only [v,Pi.sub_apply,Pi.add_apply,Pi.zero_apply,atom,peak,unitJet,Jet.raw,lead]
    ring
  rw [show 4*1-1 = 4-1 by decide,sub_sub_cancel]
  exact .sub (.add (.sub (.add (.zero) (.base 0 0 1 1 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 0 1 0 2 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 0 2 0 1 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 0 3 0 1 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

theorem lift_2 (α : k) : Lift α 1 2 := by
  let v : Stream k := 0 + atom α 0 0 1 2 0 0 - atom α 0 1 0 3 0 0 + atom α 0 2 0 2 1 0 - atom α 0 2 1 1 0 1 - atom α 0 2 1 1 0 1 + atom α 0 1 2 0 0 1
  refine ⟨atom α 1 (4-2) 2 0 0 0 - v,?_,?_⟩
  · intro y
    refine ⟨0 - 1*xx 1^2*xx 2^1 + 2*xx 0^1*xx 1^1*xx 3^1 + 1*xx 0^2*y^1 - 2*lineX α^1*xx 1^1*xx 2^2 + 1*lineX α^1*xx 1^2*xx 3^1 + 2*lineX α^1*xx 0^1*xx 2^1*xx 3^1 + 2*lineX α^1*xx 0^1*xx 1^1*y^1 - 1*lineX α^2*xx 2^3 + 1*lineX α^2*xx 1^2*y^1 + 2*lineX α^2*xx 0^1*xx 3^2 + 2*lineX α^2*xx 0^1*xx 2^1*y^1 - 1*lineX α^3*xx 2^2*xx 3^1 + 2*lineX α^3*xx 1^1*xx 3^2 + 2*lineX α^3*xx 1^1*xx 2^1*y^1 + 2*lineX α^3*xx 0^1*xx 3^1*y^1 + 1*lineX α^4*xx 2^1*xx 3^2 + 1*lineX α^4*xx 2^2*y^1 + 2*lineX α^4*xx 1^1*xx 3^1*y^1 + 1*lineX α^5*xx 3^3 + 2*lineX α^5*xx 2^1*xx 3^1*y^1 + 1*lineX α^6*xx 3^2*y^1,?_⟩
    simp only [v,Pi.sub_apply,Pi.add_apply,Pi.zero_apply,atom,peak,unitJet,Jet.raw,lead]
    ring
  rw [show 4*1-2 = 4-2 by decide,sub_sub_cancel]
  exact .add (.sub (.sub (.add (.sub (.add (.zero) (.base 0 0 1 2 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 0 1 0 3 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 0 2 0 2 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 0 2 1 1 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 0 2 1 1 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 0 1 2 0 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

theorem lift_3 (α : k) : Lift α 1 3 := by
  let v : Stream k := 0 + atom α 0 0 3 0 0 1 - atom α 0 1 2 1 0 1 - atom α 0 1 2 1 0 1 - atom α 0 0 2 1 1 0 - atom α 0 0 2 1 1 0 + atom α 0 1 1 2 1 0 + atom α 0 1 1 2 1 0 + atom α 0 1 1 2 1 0 - atom α 0 1 2 0 2 0 + atom α 0 0 1 3 0 0 - atom α 0 1 0 4 0 0
  refine ⟨atom α 1 (4-3) 3 0 0 0 - v,?_,?_⟩
  · intro y
    refine ⟨0 + 1*xx 1^4 - 3*xx 0^1*xx 1^2*xx 2^1 + 1*xx 0^2*xx 2^2 + 2*xx 0^2*xx 1^1*xx 3^1 + 1*xx 0^3*y^1 + 1*lineX α^1*xx 1^3*xx 2^1 - 4*lineX α^1*xx 0^1*xx 1^1*xx 2^2 + 1*lineX α^1*xx 0^1*xx 1^2*xx 3^1 + 4*lineX α^1*xx 0^2*xx 2^1*xx 3^1 + 3*lineX α^1*xx 0^2*xx 1^1*y^1 - 2*lineX α^2*xx 1^2*xx 2^2 + 3*lineX α^2*xx 1^3*xx 3^1 - 1*lineX α^2*xx 0^1*xx 2^3 + 3*lineX α^2*xx 0^1*xx 1^2*y^1 + 3*lineX α^2*xx 0^2*xx 3^2 + 3*lineX α^2*xx 0^2*xx 2^1*y^1 - 3*lineX α^3*xx 1^1*xx 2^3 + 2*lineX α^3*xx 1^2*xx 2^1*xx 3^1 + 1*lineX α^3*xx 1^3*y^1 + 1*lineX α^3*xx 0^1*xx 2^2*xx 3^1 + 4*lineX α^3*xx 0^1*xx 1^1*xx 3^2 + 6*lineX α^3*xx 0^1*xx 1^1*xx 2^1*y^1 + 3*lineX α^3*xx 0^2*xx 3^1*y^1 - 1*lineX α^4*xx 2^4 - 3*lineX α^4*xx 1^1*xx 2^2*xx 3^1 + 4*lineX α^4*xx 1^2*xx 3^2 + 3*lineX α^4*xx 1^2*xx 2^1*y^1 + 5*lineX α^4*xx 0^1*xx 2^1*xx 3^2 + 3*lineX α^4*xx 0^1*xx 2^2*y^1 + 6*lineX α^4*xx 0^1*xx 1^1*xx 3^1*y^1 - 2*lineX α^5*xx 2^3*xx 3^1 + 3*lineX α^5*xx 1^1*xx 2^1*xx 3^2 + 3*lineX α^5*xx 1^1*xx 2^2*y^1 + 3*lineX α^5*xx 1^2*xx 3^1*y^1 + 3*lineX α^5*xx 0^1*xx 3^3 + 6*lineX α^5*xx 0^1*xx 2^1*xx 3^1*y^1 + 1*lineX α^6*xx 2^3*y^1 + 3*lineX α^6*xx 1^1*xx 3^3 + 6*lineX α^6*xx 1^1*xx 2^1*xx 3^1*y^1 + 3*lineX α^6*xx 0^1*xx 3^2*y^1 + 2*lineX α^7*xx 2^1*xx 3^3 + 3*lineX α^7*xx 2^2*xx 3^1*y^1 + 3*lineX α^7*xx 1^1*xx 3^2*y^1 + 1*lineX α^8*xx 3^4 + 3*lineX α^8*xx 2^1*xx 3^2*y^1 + 1*lineX α^9*xx 3^3*y^1,?_⟩
    simp only [v,Pi.sub_apply,Pi.add_apply,Pi.zero_apply,atom,peak,unitJet,Jet.raw,lead]
    ring
  rw [show 4*1-3 = 4-3 by decide,sub_sub_cancel]
  exact .sub (.add (.sub (.add (.add (.add (.sub (.sub (.sub (.sub (.add (.zero) (.base 0 0 3 0 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 0 1 2 1 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 0 1 2 1 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 0 0 2 1 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 0 0 2 1 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 0 1 1 2 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 0 1 1 2 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 0 1 1 2 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 0 1 2 0 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 0 0 1 3 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))) (.base 0 1 0 4 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

end Pine71.Contact.Mix
end
end PartP16MixBase

section PartP16MixPower
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3600000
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


theorem Lift.join {u v : ℕ} (h : Lift α i z) (h' : Lift α u v) (hz : z ≤ 3*i)
    (hv : v ≤ 3*u) (ha : z-2*i + (v-2*u) ≤ z+v-2*(i+u)) :
    Lift α (i+u) (z+v) := by
  obtain ⟨x,hx,he⟩ := h
  obtain ⟨y,hy,hf⟩ := h'
  refine ⟨x*y,?_,?_⟩
  · intro j
    rw [Pi.mul_apply,mul_add,pow_add]
    exact mul_dvd_mul (hx j) (hy j)
  have t : Pack α (i+z) (i+z) (4*i) i (i+(z-2*i)) (2*i) (i+1) x := by
    have h₀ : Pack α (i+z) (i+z) (4*i) i (i+(z-2*i)) (2*i) (i+1) (atom α i (4*i-z) z 0 0 0) :=
      .base _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    simpa only [sub_sub_cancel] using h₀.sub (he.mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl (by omega))
  have s : Pack α (u+v) (u+v) (4*u) u (u+(v-2*u)) (2*u) (u+1) (atom α u (4*u-v) v 0 0 0) :=
    .base _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have ha := (he.mul s).add ((t.mul hf).mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl (by omega))
  rw [sub_mul,mul_sub,sub_add_sub_cancel,atom_mul,show 4*i-z+(4*u-v)=4*(i+u)-(z+v) by omega] at ha
  exact ha.mono (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem lift_all (α : k) (hz : z ≤ 3*i) : Lift α i z := by
  induction i generalizing z with
  | zero =>
    rw [show z = 0 by omega]
    refine ⟨atom α 0 0 0 0 0 0,fun _ => by simp,?_⟩
    rw [show 4*0-0=0 by decide,sub_self]
    exact .zero
  | succ i ih =>
    let j := if 2*(i+1) < z then 3 else min 2 z
    have step (t : ℕ) (ht : t ≤ 3) : Lift α 1 t := by
      interval_cases t
      · exact lift_0 _
      · exact lift_1 _
      · exact lift_2 _
      · exact lift_3 _
    have hj := step j (by unfold j; split <;> omega)
    have ht : z-j ≤ 3*i ∧ j ≤ 3*1 ∧ z-j-2*i + (j-2*1) ≤ z-j+j-2*(i+1) ∧ z-j+j = z := by
      unfold j;split <;> omega
    have hh := (ih ht.1).join hj ht.1 ht.2.1 ht.2.2.1
    rwa [ht.2.2.2] at hh

end Pine71.Contact.Mix
end
end PartP16MixPower

section PartP16MixTicket
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3600000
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

open Tickets.Fourth
variable {S : Submodule k (Stream k)} {o : ℕ}

def block (q : ℕ) (F : Form k) : Stream k := fun _ => homogeneousComponent q F
theorem block_add (F G : Form k) : block q (F+G) = block q F+block q G := by
  ext1; simp only [block,map_add,Pi.add_apply]
theorem block_sub (F G : Form k) : block q (F-G) = block q F-block q G := by
  ext1; simp only [block,map_sub,Pi.sub_apply]
theorem block_zero : block q (0 : Form k) = 0 := by
  ext1; simp [block]
theorem block_raw (α : k) (h a b c d : ℕ) (he : a+b+c+d = q) :
    block q ((unitJet α).raw h a b c d) = atom α 0 h a b c d := by
  ext1
  simp only [block,homogeneousComponent_of_mem (raw_hom ..),atom,pow_zero,one_mul]
  split <;> first | rfl | omega

theorem filter_pack (ht : (unitJet α).FourthNarrow s w t l p r F) :
    Pack α q q w l p r 1 (block q F) := by
  induction ht with
  | zero => rw [block_zero]; exact .zero
  | add _ _ u v => rw [block_add];exact u.add v
  | sub _ _ u v => rw [block_sub];exact u.sub v
  | base h a b c d h₁ h₂ h₃ h₄ h₅ h₆ =>
    by_cases he : a+b+c+d=q
    · rw [block_raw _ _ _ _ _ _ he]
      exact .base _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by decide)
    have hz : block q ((unitJet α).raw h a b c d) = 0 := by
      ext1
      simp only [block,homogeneousComponent_of_mem (raw_hom ..),Pi.zero_apply]
      split <;> first | rfl | omega
    rw [hz]; exact .zero

theorem filter_mem (ht : (unitJet α).FourthNarrow s w t l p r F)
    (hs : ∀ h' a b c d, a+b+c+d=q → s ≤ b+2*c+3*d → b+2*c+3*d ≤ w →
      (s = b+2*c+3*d → t ≤ c+2*d) → d ≤ l → c+d ≤ p → c+2*d ≤ r →
      atom α i (h+h') (o+a) b c d ∈ S) :
    atom α i h o 0 0 0 * block q F ∈ S := by
  induction ht with
  | zero => rw [block_zero,mul_zero]; exact S.zero_mem
  | add _ _ u v => rw [block_add,mul_add];exact S.add_mem u v
  | sub _ _ u v => rw [block_sub,mul_sub];exact S.sub_mem u v
  | base h' a b c d h₁ h₂ h₃ h₄ h₅ h₆ =>
    by_cases he : a+b+c+d=q
    · rw [block_raw _ _ _ _ _ _ he,atom_mul,Nat.add_zero,zero_add,zero_add,zero_add]
      exact hs _ _ _ _ _ he h₁ h₂ h₃ h₄ h₅ h₆
    have hz : block q ((unitJet α).raw h' a b c d) = 0 := by
      ext1
      simp only [block,homogeneousComponent_of_mem (raw_hom ..),Pi.zero_apply]
      split <;> first | rfl | omega
    rw [hz,mul_zero]; exact S.zero_mem

theorem filter_dvd (hf : lineX α^m ∣ F) (y : Form k) : lineX α^m ∣ block q F y := by
  rw [block,lineX,←map_pow,C_dvd_iff_dvd_coeff]
  rw [lineX,←map_pow,C_dvd_iff_dvd_coeff] at hf
  intro x
  rw [coeff_homogeneousComponent]
  split
  · exact hf x
  exact dvd_zero _

theorem buy (α : k) (hw : b+2*c+3*d ≤ w) (hd : d ≤ l) (hc : c+d ≤ p) (hr : c+2*d ≤ r)
    (hg : u = capGain a b c (w-(b+2*c+3*d)) (l-d) (p-(c+d)) (r-(c+2*d))) (h : ℕ) :
    ∃ G, lineX α^(a+u+h) ∣ G ∧
      (unitJet α).FourthNarrow (b+2*c+3*d) w (c+2*d+1) l p r (G-(unitJet α).raw h a b c d) := by
  obtain ⟨v,hv,he⟩ := allocate (contact α) hg
  have ht : (unitJet α).FourthNarrow (3*d) (3*d) (2*d) d d (2*d) ((unitJet α).raw h 0 0 0 d) :=
    .base _ _ _ _ _ (by omega) (by omega) (by omega) le_rfl (by omega) (by omega)
  have hm := he.mul ht
  simp only [sub_mul,Jet.raw_mul,zero_add,Nat.add_zero] at hm
  refine ⟨v*(unitJet α).raw h 0 0 0 d,?_,hm.expand (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  rw [pow_add,Jet.raw]
  exact mul_dvd_mul hv (show (unitJet α).t^h ∣ _ by simp)

end Pine71.Contact.Mix
end
end PartP16MixTicket

section PartP16MixTrade
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3600000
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

open Tickets.Fourth
variable {S : Submodule k (Stream k)} {o g : ℕ}

theorem spend (hi : g ≤ i) (hz : z ≤ 3*g)
    (ht : m ≤ 5*g+o+u) (hf : lineX α^u ∣ F)
    (hp : Pack α q q w l p r 1 (block q F))
    (kill : ∀ x : Stream k, (∀ y, lineX α^m ∣ x y) → x ∈ S)
    (low : ∀ x, Pack α (i+z+o+q) (i+z+q) (4*i+w) (i+l) (i+(z-2*g)+p) (2*i+r) i x → x ∈ S) :
    atom α i (4*g-z) (z+o) 0 0 0 * block q F ∈ S := by
  obtain ⟨x,hx,he⟩ := lift_all α hz
  have ha : Pack α (i-g+o) (i-g) (4*(i-g)) (i-g) (i-g) (2*(i-g)) (i-g+1)
      (atom α (i-g) 0 o 0 0 0) :=
    .base _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hc := low _ (((he.mul ha).mul hp).mono (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  have hd : x * atom α (i-g) 0 o 0 0 0 * block q F ∈ S := by
    apply kill
    intro y
    refine (pow_dvd_pow _ ht).trans ?_
    rw [Pi.mul_apply,Pi.mul_apply,pow_add,pow_add]
    refine mul_dvd_mul (mul_dvd_mul (hx y) ?_) (filter_dvd hf y)
    rw [atom,Jet.raw]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (contact α).first _) _) _) _) _) _
  rw [sub_mul,sub_mul,atom_mul,Nat.add_sub_of_le hi,Nat.add_zero] at hc
  simpa only [sub_add_cancel] using S.add_mem hc hd

theorem trade (hi : g ≤ i) (hz : z ≤ 3*g)
    (hw : b+2*c+3*d ≤ w) (hd : d ≤ l) (hc : c+d ≤ p) (hr : c+2*d ≤ r)
    (hg : u = capGain a b c (w-(b+2*c+3*d)) (l-d) (p-(c+d)) (r-(c+2*d)))
    (ht : m ≤ 5*g+o+(a+u+h))
    (kill : ∀ x : Stream k, (∀ y, lineX α^m ∣ x y) → x ∈ S)
    (low : ∀ x, Pack α (i+z+o+(a+b+c+d)) (i+z+(a+b+c+d)) (4*i+w) (i+l) (i+(z-2*g)+p) (2*i+r) i x → x ∈ S)
    (late : ∀ h' a' b' c' d', a'+b'+c'+d'=a+b+c+d → b+2*c+3*d ≤ b'+2*c'+3*d' →
      b'+2*c'+3*d' ≤ w → (b+2*c+3*d = b'+2*c'+3*d' → c+2*d < c'+2*d') →
      d' ≤ l → c'+d' ≤ p → c'+2*d' ≤ r →
      atom α i (4*g-z+h') (z+o+a') b' c' d' ∈ S) :
    atom α i (4*g-z+h) (z+o+a) b c d ∈ S := by
  obtain ⟨F,hF,hn⟩ := buy α hw hd hc hr hg h
  have hg₀ : (unitJet α).FourthNarrow (b+2*c+3*d) w (c+2*d) l p r ((unitJet α).raw h a b c d) :=
    .base _ _ _ _ _ le_rfl hw (by omega) hd hc hr
  have hm := (hn.expand le_rfl (Nat.le_succ _) le_rfl le_rfl le_rfl).add hg₀
  rw [sub_add_cancel] at hm
  have he := spend hi hz ht hF (filter_pack (q:=a+b+c+d) hm) kill low
  have hL := filter_mem (i:=i) (h:=4*g-z) (o:=z+o) (S:=S) (q:=a+b+c+d) hn late
  rw [block_sub,block_raw _ _ _ _ _ _ rfl,mul_sub,atom_mul,Nat.add_zero,zero_add,zero_add,zero_add] at hL
  simpa only [sub_sub_cancel] using S.sub_mem he hL

end Pine71.Contact.Mix
end
end PartP16MixTrade

section PartP16MixCut
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3600000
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

open Tickets.Fourth
variable {B g x y : ℕ}

structure Line where
  b : ℕ
  c : ℕ
  s : ℕ
  e : ℕ
  f : ℕ
  r : ℕ

namespace Line
def gain (L : Line) (x y : ℕ) :=
  capGain x L.b L.c L.s L.e (L.f-y) L.r

theorem mono (L : Line) (h : x ≤ y) (hu : v ≤ u) : L.gain x u ≤ L.gain y v := by
  unfold gain capGain Tickets.pairedGain Tickets.gain Tickets.limit
  dsimp only
  gcongr

theorem triple (L : Line) : L.gain x y ≤ 3*x := by
  exact (min_le_left ..).trans ((min_le_left ..).trans ((min_le_left ..).trans (min_le_left ..)))

def room (B x : ℕ) := min x (B-x)

def Ready (L : Line) (m B x g : ℕ) : Prop :=
  ∃ z, z ≤ 3*g ∧ z ≤ room B x ∧ z-2*g ≤ L.f ∧
    4*g-z+g ≤ m-(x+L.gain (room B x) 0) ∧
    L.gain (room B x) 0 ≤ L.gain (room B x-z) (z-2*g)

/-- Select a prefix on which an order-g product fits. -/
def test (L : Line) (B u t g z : ℕ) : Bool :=
  decide (t+2*z ≤ B ∧ z-2*g ≤ L.f ∧ u ≤ L.gain (min t (B-(t+2*z))) (z-2*g))

def trim (L : Line) (B u t g : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => if L.test B u t g (j+1) then j+1 else L.trim B u t g j

theorem trimmed (L : Line) (B u t g n : ℕ) :
    L.trim B u t g n ≤ n ∧ (L.trim B u t g n = 0 ∨ L.test B u t g (L.trim B u t g n)) := by
  induction n with
  | zero => exact ⟨le_rfl,Or.inl rfl⟩
  | succ n ih =>
    rw [trim]
    split
    · exact ⟨le_rfl,Or.inr ‹_›⟩
    exact ⟨Nat.le_succ_of_le ih.1,ih.2⟩

def front (L : Line) (m B g : ℕ) :=
  let u := L.gain m 0
  if 5*g+u ≤ m then
    let t := m-(5*g+u)
    t+1+L.trim B u t g (3*g)
  else 0

def back (m B g : ℕ) := (3*B+5*g+1-m)/2

theorem from_front (L : Line) (hx : x < L.front m B g) : L.Ready m B x g := by
  let u := L.gain m 0
  let t := m-(5*g+u)
  have he : 5*g+u ≤ m ∧ x < t+1+L.trim B u t g (3*g) := by
    unfold front at hx
    dsimp only at hx
    split at hx
    · exact ⟨‹_›,hx⟩
    omega
  have ht : t+5*g+u=m := by unfold t; omega
  have h₀ := L.trimmed B u t g (3*g)
  have hm : L.gain (room B x) 0 ≤ u := L.mono (show room B x ≤ m by unfold room;omega) le_rfl
  by_cases hv : x ≤ t
  · exact ⟨0,by omega,by omega,by omega,by omega,by simp⟩
  let z := L.trim B u t g (3*g)
  have hz : z ≤ 3*g := h₀.1
  have h₁ : L.test B u t g z := h₀.2.resolve_left (by omega)
  rw [test,decide_eq_true_eq] at h₁
  refine ⟨x-t,by omega,by unfold room;omega,by omega,by omega,hm.trans (h₁.2.2.trans ?_)⟩
  apply L.mono
  · unfold room;omega
  omega

theorem from_back (L : Line) (hx : back m B g ≤ x) (hb : x ≤ B) : L.Ready m B x g := by
  have hh : L.gain (room B x) 0 ≤ 3*(B-x) := L.triple.trans (by unfold room;omega)
  unfold back at hx
  exact ⟨0,by omega,by omega,by omega,by omega,by simp⟩

end Line

end Pine71.Contact.Mix
end
end PartP16MixCut

section PartP16MixFee
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3600000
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

variable {B g x y : ℕ}

namespace Line

def tick (L : Line) (m B x g : ℕ) :=
  if x < L.front m B g ∨ back m B g ≤ x then 1 else 0
def saving (L : Line) (m B x i : ℕ) := ∑ j ∈ range i, L.tick m B x (j+1)
def price (L : Line) (m B x i : ℕ) :=
  m-(x+L.gain (room B x) 0)-L.saving m B x i

theorem choose (L : Line) (m i : ℕ) (hb : x ≤ B) :
    ∃ g, L.saving m B x i ≤ g ∧ g ≤ i ∧ L.Ready m B x g := by
  induction i with
  | zero =>
    exact ⟨0,by simp [saving],le_rfl,0,le_rfl,by omega,by omega,by omega,by simp⟩
  | succ i ih =>
    obtain ⟨g,hg,hi,hr⟩ := ih
    rw [saving,sum_range_succ,tick]
    unfold saving at hg
    split
    · rename_i h
      exact ⟨i+1,by omega,le_rfl,h.elim L.from_front (fun hx => L.from_back hx hb)⟩
    exact ⟨g,by omega,by omega,hr⟩

theorem price_eq (L : Line) (m i : ℕ) (hb : x ≤ B) :
    L.price m B x i + L.saving m B x i = m-(x+L.gain (room B x) 0) := by
  obtain ⟨g,hg,_,z,_,_,_,hz,_⟩ := L.choose m i hb
  unfold price
  omega

def bonus (L : Line) (m B n i : ℕ) :=
  loop (fun j => min n (L.front m B (j+1)) + (n-max (L.front m B (j+1)) (back m B (j+1)))) i

theorem bonus_eq (L : Line) (m B n i : ℕ) :
    L.bonus m B n i = ∑ x ∈ range n, L.saving m B x i := by
  rw [bonus,loop_eq]
  simp only [saving]
  rw [sum_comm (s:=range n)]
  refine sum_congr rfl fun j _ => ?_
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,tick,←ih]
    split <;> omega
end Line

variable {D W H P R K N : ℕ}

def lane (w l p r b c d : ℕ) : Line :=
  ⟨b,c,w-(b+2*c+3*d),l-d,p-(c+d),r-(c+2*d)⟩

def due (i m w l p r K a b c d : ℕ) :=
  (lane w l p r b c d).price m (K-2*(b+c+d)) a i

theorem exchange {S : Submodule k (Stream k)}
    (hw : b+2*c+3*d ≤ w) (hd : d ≤ l) (hc : c+d ≤ p) (hr : c+2*d ≤ r)
    (ht : a+b+c+d+(b+c+d) ≤ K) (hh : due i m w l p r K a b c d ≤ h)
    (kill : ∀ x : Stream k, (∀ y, lineX α^m ∣ x y) → x ∈ S)
    (low : ∀ x, Pack α (i+a+b+c+d) (i+K-(a+b+c+d)) (4*i+w) (i+l) (i+p) (2*i+r) i x → x ∈ S)
    (late : ∀ h' a' b' c' d', a'+b'+c'+d'=a+b+c+d → b+2*c+3*d ≤ b'+2*c'+3*d' →
      b'+2*c'+3*d' ≤ w → (b+2*c+3*d = b'+2*c'+3*d' → c+2*d < c'+2*d') →
      d' ≤ l → c'+d' ≤ p → c'+2*d' ≤ r → a'+b'+c'+d'+(b'+c'+d') ≤ K →
      atom α i h' a' b' c' d' ∈ S) :
    atom α i h a b c d ∈ S := by
  let L := lane w l p r b c d
  let B := K-2*(b+c+d)
  let A := Line.room B a
  let o := a-A
  obtain ⟨g,hg,hi,z,hz,hA,hp,hx,he⟩ := L.choose m i (show a ≤ B by unfold B;omega)
  change z ≤ A at hA
  change z-2*g ≤ p-(c+d) at hp
  change m-(a+L.gain A 0)-L.saving m B a i ≤ h at hh
  change 4*g-z+g ≤ m-(a+L.gain A 0) at hx
  change L.gain A 0 ≤ L.gain (A-z) (z-2*g) at he
  have ha : A ≤ a ∧ A+2*(b+c+d)+a ≤ K := by unfold A Line.room B;omega
  have h₀ : z+o+(A-z)=a := by unfold o;omega
  have h₁ : 4*g-z+(h-(4*g-z))=h := by omega
  have hu : L.gain (A-z) (z-2*g) = Tickets.Fourth.capGain (A-z) b c (w-(b+2*c+3*d)) (l-d)
      (p-(z-2*g)-(c+d)) (r-(c+2*d)) := by
    unfold L lane Line.gain
    dsimp only
    rw [show p-(c+d)-(z-2*g)=p-(z-2*g)-(c+d) by omega]
  rw [← h₁,← h₀]
  refine trade hi hz hw hd (by omega) hr hu (by omega) kill (fun x hx => low x ?_) ?_
  · exact hx.mono (by omega) (by omega) le_rfl le_rfl (by omega) le_rfl le_rfl
  intro h' a' b' c' d' ht' hw' hw'' he' hd' hc' hr'
  exact late _ _ _ _ _ (by omega) hw' hw'' he' hd' (by omega) hr' (by omega)

end Pine71.Contact.Mix
end
end PartP16MixFee

section PartP16MixSpan
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3600000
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

structure Quota where
  D : ℕ
  W : ℕ
  H : ℕ
  P : ℕ
  K : ℕ
  R : ℕ
  N : ℕ
  M : ℕ

namespace Quota
def Ok (T : Quota) (i a b c d : ℕ) :=
  i ≤ T.N ∧ i+a+b+c+d ≤ T.D ∧ 4*i+b+2*c+3*d ≤ T.W ∧ i+d ≤ T.H ∧
  i+c+d ≤ T.P ∧ 2*i+c+2*d ≤ T.R ∧ 2*i+a+b+c+d+(b+c+d) ≤ T.K

def price (T : Quota) (i a b c d : ℕ) :=
  due i T.M (T.W-4*i) (T.H-i) (T.P-i) (T.R-2*i) (T.K-2*i) a b c d

variable {S : Submodule k (Stream k)} {T : Quota}
theorem earlier (ok : T.Ok i a b c d)
    (ih : ∀ j, j < i → ∀ {a b c d h}, T.Ok j a b c d → atom α j h a b c d ∈ S)
    {x : Stream k} (ht : Pack α (i+a+b+c+d) (i+(T.K-2*i)-(a+b+c+d)) (4*i+(T.W-4*i))
        (i+(T.H-i)) (i+(T.P-i)) (2*i+(T.R-2*i)) i x) : x ∈ S := by
  induction ht with
  | zero => exact S.zero_mem
  | add _ _ h₁ h₂ => exact S.add_mem h₁ h₂
  | sub _ _ h₁ h₂ => exact S.sub_mem h₁ h₂
  | base j h a' b' c' d' _ _ _ _ _ _ hj =>
    apply ih j hj
    unfold Ok at *
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

theorem reduce (kill : ∀ x : Stream k, (∀ y, lineX α^T.M ∣ x y) → x ∈ S)
    (paid : ∀ i h a b c d, T.Ok i a b c d → h < T.price i a b c d → atom α i h a b c d ∈ S)
    (ok : T.Ok i a b c d) : atom α i h a b c d ∈ S := by
  induction i using Nat.strong_induction_on generalizing h a b c d with
  | ind i ih =>
    suffices ∀ u v h a b c d, T.Ok i a b c d → T.W-(b+2*c+3*d)<u → T.R-(c+2*d)<v →
        atom α i h a b c d ∈ S from this (T.W+1) (T.R+1) _ _ _ _ _ ok (by omega) (by omega)
    clear ok h a b c d
    intro u
    induction u with
    | zero => intros;omega
    | succ u hu =>
      intro v
      induction v with
      | zero => intros;omega
      | succ v hv =>
        intro h a b c d ht he hf
        by_cases hh : h < T.price i a b c d
        · exact paid _ _ _ _ _ _ ht hh
        have h₀ : T.Ok i a b c d := ht
        unfold Ok at ht
        unfold price at hh
        refine exchange (by omega) (by omega) (by omega) (by omega) (by omega) (le_of_not_gt hh)
          kill (fun _ hx => earlier h₀ ih hx) ?_
        intro h' a' b' c' d' hd hw hw' hr h₁ h₂ h₃ h₄
        have ht' : T.Ok i a' b' c' d' := by
          unfold Ok
          refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> omega
        by_cases hm : b+2*c+3*d=b'+2*c'+3*d'
        · exact hv _ _ _ _ _ ht' (by omega) (by omega)
        exact hu (T.R+1) _ _ _ _ _ ht' (by omega) (by omega)
end Quota

end Pine71.Contact.Mix
end
end PartP16MixSpan

section PartP16MixSum
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3600000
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

variable {B : ℕ}

namespace Line
open JointSeed

def t₀ (L : Line) := min (2*L.r) (L.r+min L.e L.c)
def small (L : Line) := reduceR L.e L.f L.t₀
def middle (L : Line) := reduceF L.e L.f L.t₀
def last (L : Line) := reduceU L.b L.c L.s L.e L.f L.t₀
def left (L : Line) (m n : ℕ) := clippedRamp m n L.small L.middle L.last
def right (L : Line) (m B n : ℕ) := reverseRamp m B n L.small L.middle L.last

theorem gain_eq (L : Line) (x : ℕ) :
    L.gain x 0 = min (min (3*x) (2*x+L.small)) (min (x+L.middle+L.small) L.last) := by
  unfold gain
  rw [Nat.sub_zero]
  exact capEq ..

theorem left_eq (L : Line) (m n : ℕ) :
    L.left m n = ∑ x ∈ range n, (m-(x+L.gain x 0)) := by
  rw [left,clipped_eq _ _ _ _ _ (show L.small ≤ L.middle from reduceRF ..)]
  simp only [gain_eq]

theorem right_eq (L : Line) (m B n : ℕ) :
    L.right m B n = ∑ x ∈ range n, (m+x-(B+L.gain x 0)) := by
  rw [right,reverse_eq _ _ _ _ _ _ (show L.small ≤ L.middle from reduceRF ..)]
  simp only [gain_eq]

def sum (L : Line) (m B n i : ℕ) :=
  let t := min n (B/2+1)
  let u := B+1-t
  L.left m t + (L.right m B u - L.right m B (u-(n-t))) - L.bonus m B n i

theorem sum_eq (L : Line) (m i : ℕ) (hn : n ≤ B+1) :
    L.sum m B n i = ∑ x ∈ range n, L.price m B x i := by
  let t := min n (B/2+1)
  let u := B+1-t
  have ht : t ≤ n := min_le_left ..
  have hu : n-t ≤ u := by unfold u;omega
  change L.left m t + (L.right m B u - L.right m B (u-(n-t))) - L.bonus m B n i = _
  rw [left_eq,right_eq,right_eq,endSum _ hu,bonus_eq]
  suffices (∑ x ∈ range t, (m-(x+L.gain x 0))) +
      (∑ x ∈ range (n-t), (m+(u-1-x)-(B+L.gain (u-1-x) 0))) =
      ∑ x ∈ range n, (m-(x+L.gain (room B x) 0)) by
    rw [this]
    have he (x : ℕ) (hx : x ∈ range n) := (L.price_eq m i (show x ≤ B by rw [mem_range] at hx;omega)).symm
    rw [sum_congr rfl he,sum_add_distrib,Nat.add_sub_cancel]
  conv_rhs => rw [← Nat.add_sub_of_le ht,sum_range_add]
  refine congrArg₂ Nat.add ?_ ?_
  · refine sum_congr rfl fun x hx => ?_
    have he : room B x = x := by rw [mem_range] at hx;unfold room;unfold t at hx;omega
    rw [he]
  refine sum_congr rfl fun x hx => ?_
  rw [mem_range] at hx
  have h₁ : room B (t+x) = u-1-x := by unfold room;unfold u t at *;omega
  rw [h₁]
  unfold u
  omega
end Line

end Pine71.Contact.Mix
end
end PartP16MixSum

section PartP16MixRows
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3600000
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

namespace Quota
variable {T : Quota} {x : Shape}

instance (T : Quota) (i a b c d : ℕ) : Decidable (T.Ok i a b c d) := by
  unfold Ok
  infer_instance

def tiles (T : Quota) (i : ℕ) := (entries (T.D-i) (T.W-4*i) (T.H-i)).filter
  (fun x => T.Ok i (x 0) (x 1) (x 2) (x 3))

theorem tile : x ∈ T.tiles i ↔ T.Ok i (x 0) (x 1) (x 2) (x 3) := by
  rw [tiles,mem_filter,entry,deg_eq,ord_eq]
  unfold Ok
  omega

def charge (T : Quota) (i : ℕ) (x : Shape) := T.price i (x 0) (x 1) (x 2) (x 3)
def bill (T : Quota) (i : ℕ) := ∑ x ∈ T.tiles i,T.charge i x
def ceiling (T : Quota) (i : ℕ) := T.M*178305-i*132140
def size (T : Quota) (i : ℕ) := ∑ x ∈ T.tiles i,(T.ceiling i-132140*x.degree)

def count (T : Quota) (i b c d : ℕ) :=
  min (T.D+1-(i+b+c+d)) (T.K+1-2*(i+b+c+d))

def clipped (T : Quota) (i : ℕ) (f : ℕ → ℕ → ℕ → ℕ) (b c d : ℕ) :=
  if T.Ok i 0 b c d then f b c d else 0

theorem form (T : Quota) (i : ℕ) (F : Shape → ℕ) (f : ℕ → ℕ → ℕ → ℕ)
    (hs : ∀ b c d,T.Ok i 0 b c d →
      f b c d = ∑ a ∈ range (T.count i b c d), F (vec a b c d)) :
    rows (T.W-4*i) (T.H-i) (T.clipped i f) = ∑ x ∈ T.tiles i,F x := by
  rw [tiles,sum_filter]
  refine rows_eq fun b c d _ _ => ?_
  have eq (a : ℕ) : T.Ok i (vec a b c d 0) (vec a b c d 1) (vec a b c d 2) (vec a b c d 3) ↔
      T.Ok i 0 b c d ∧ a < T.count i b c d := by
    change T.Ok i a b c d ↔ _
    unfold Ok count
    omega
  by_cases h : T.Ok i 0 b c d
  · rw [clipped,if_pos h,hs _ _ _ h]
    have hn : T.count i b c d ≤ (T.D-i)+1-(b+c+d) := by unfold count; omega
    refine Eq.trans ?_ (sum_subset (range_mono hn) ?_)
    · refine sum_congr rfl fun a ha => ?_
      rw [if_pos ((eq a).mpr ⟨h,mem_range.mp ha⟩)]
    intro a ha he
    rw [if_neg (fun hx => he (mem_range.mpr ((eq a).mp hx).2))]
  rw [clipped,if_neg h]
  exact (sum_eq_zero fun a _ => if_neg (fun hx => h ((eq a).mp hx).1)).symm

def area (T : Quota) (i b c d : ℕ) :=
  ramp (T.ceiling i-(b+c+d)*132140) 132140 (T.count i b c d)
def cost (T : Quota) (i b c d : ℕ) :=
  (lane (T.W-4*i) (T.H-i) (T.P-i) (T.R-2*i) b c d).sum
    T.M (T.K-2*i-2*(b+c+d)) (T.count i b c d) i

theorem area_eq (T : Quota) (i : ℕ) :
    rows (T.W-4*i) (T.H-i) (T.clipped i (T.area i)) = T.size i := by
  refine T.form i _ _ ?_
  intro b c d hw
  rw [area,ramp_eq (by decide)]
  refine sum_congr rfl fun a _ => ?_
  rw [deg_eq,←Nat.sub_add_eq]
  change T.ceiling i-((b+c+d)*132140+a*132140)=T.ceiling i-132140*(a+b+c+d)
  rw [show (b+c+d)*132140+a*132140=132140*(a+b+c+d) by ring]

theorem cost_eq (T : Quota) (i : ℕ) :
    rows (T.W-4*i) (T.H-i) (T.clipped i (T.cost i)) = T.bill i := by
  refine T.form i _ _ ?_
  intro b c d hw
  exact Line.sum_eq _ _ _ (by unfold count; omega)

def subrow (T : Quota) (i : ℕ) (f : ℕ → ℕ → ℕ → ℕ) (d : ℕ) :=
  if d ≤ T.H-i then
    loop (fun c => loop (fun b => T.clipped i f b c d) (T.W-4*i-3*d-2*c+1))
      ((T.W-4*i-3*d)/2+1) else 0
end Quota

end Pine71.Contact.Mix
end
end PartP16MixRows

section PartP16MixModel
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3600000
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

namespace Quota
variable {T : Quota} {x : Shape}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)

abbrev Output (α : k) (m : ℕ) := Form k → Image α m
def record (α : k) (m : ℕ) : Stream k →ₗ[k] Output α m :=
  LinearMap.pi fun y => (project α m).comp (LinearMap.proj y)
def stamp (α : k) (m i : ℕ) : Form k →ₗ[k] Output α m :=
  LinearMap.pi fun y => (project α m).comp (LinearMap.mulLeft k (peak α y^i))

def keys (T : Quota) := (range (T.N+1)).sigma fun i =>
  (T.tiles i).sigma fun x => range (T.charge i x)
theorem keys_card (T : Quota) : T.keys.card = ∑ i ∈ range (T.N+1), T.bill i := by
  simp [keys,card_sigma,bill]

def col (α : k) (T : Quota) (j : ↥T.keys) :=
  let x := j.val.2.1
  record α T.M (atom α j.val.1 j.val.2.2 (x 0) (x 1) (x 2) (x 3))

def pool (α : k) (T : Quota) : Submodule k (Output α T.M) :=
  Submodule.span k (Set.range (col α T))

instance finite_pool : Module.Finite k (pool α T) :=
  Module.Finite.span_of_finite _ (Set.finite_range _)

theorem bound (α : k) (T : Quota) :
    finrank k (pool α T) ≤ ∑ i ∈ range (T.N+1),T.bill i := by
  rw [pool,←keys_card,←Fintype.card_coe]
  refine (finrank_span_le_card _).trans ?_
  rw [Set.toFinset_card]
  exact Fintype.card_range_le _

theorem raw_tile (α : k) (h : ℕ) (ht : T.Ok i a b c d) :
    stamp α T.M i ((unitJet α).raw h a b c d) ∈ pool α T := by
  let S := (pool α T).comap (record α T.M)
  have kill (x : Stream k) (hx : ∀ y, lineX α^T.M ∣ x y) : x ∈ S := by
    change record α T.M x ∈ pool α T
    have hz : record α T.M x = 0 := by
      ext1 y
      exact project_zero.mpr (hx y)
    rw [hz]
    exact Submodule.zero_mem _
  have paid (j h a b c d : ℕ) (ok : T.Ok j a b c d) (hh : h < T.price j a b c d) :
      atom α j h a b c d ∈ S := by
    have hm : (⟨j,⟨vec a b c d,h⟩⟩ : Σ _ : ℕ, Σ _ : Shape, ℕ) ∈ T.keys :=
      mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ok.1),
        mem_sigma.mpr ⟨tile.mpr ok,mem_range.mpr hh⟩⟩
    change record α T.M (atom α j h a b c d) ∈ Submodule.span k (Set.range (col α T))
    exact Submodule.subset_span (Set.mem_range.mpr ⟨⟨_,hm⟩,rfl⟩)
  exact reduce (h:=h) kill paid ht

theorem raw_times (α : k) (h : ℕ) (ht : T.Ok i a b c d) (P : Polynomial k) :
    stamp α T.M i (cc P*(unitJet α).raw h a b c d) ∈ pool α T := by
  induction P using Polynomial.induction_on generalizing h with
  | C x =>
    rw [←inner_smul,map_smul]
    exact Submodule.smul_mem _ _ (raw_tile α h ht)
  | add P Q ih ih' =>
    rw [map_add,add_mul,map_add]
    exact Submodule.add_mem _ (ih h) (ih' h)
  | monomial j x ih =>
    rw [pow_succ,←mul_assoc,map_mul cc]
    have he (Q : Form k) : Q*cc Polynomial.X*(unitJet α).raw h a b c d =
        Q*(unitJet α).raw (h+1) a b c d + α • (Q*(unitJet α).raw h a b c d) := by
      rw [raw_succ,inner_smul,lineX,localX,map_sub]
      ring
    rw [he,map_add,map_smul]
    exact Submodule.add_mem _ (ih _) (Submodule.smul_mem _ _ (ih _))

theorem shifted_times (α β : k) (ht : T.Ok i a b c d) (P : Polynomial k) :
    stamp α T.M i (cc P*(cc (Polynomial.C β)+lead α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
      pool α T := by
  rw [add_comm _ (lead α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
  refine Submodule.sum_mem _ fun j hj => ?_
  have h₀ : j ≤ a := Nat.le_of_lt_succ (mem_range.mp hj)
  have h₁ : T.Ok i j b c d := by
    unfold Ok at *
    omega
  have he := raw_times α 0 h₁ (P*Polynomial.C β^(a-j)*(a.choose j:Polynomial k))
  rw [map_mul cc,map_mul cc,map_pow cc,map_natCast cc] at he
  simp only [unitJet,Jet.raw,pow_zero,one_mul] at he
  convert he using 2
  ring

theorem mono_tile (α β : k) (hx : x ∈ T.tiles i) (P : Polynomial k) :
    stamp α T.M i (tube α β (monomial x P)) ∈ pool α T := by
  rw [mono_eq]
  simp only [map_mul (tube α β),map_pow (tube α β),tube_C,tube_X,Matrix.cons_val]
  have ht := shifted_times α β (tile.mp hx) (P*2^(x 2)*6^(x 3))
  rw [map_mul cc,map_mul cc,map_pow cc,map_pow cc,map_ofNat cc,map_ofNat cc] at ht
  change stamp α T.M i (cc P * (cc (Polynomial.C β)+lead α)^(x 0) * xx 0^(x 1) *
    (-2*xx 1)^(x 2)*(6*xx 2)^(x 3)) ∈ _
  rw [show -2*xx 1=2*(-xx 1) by ring,mul_pow,mul_pow]
  convert ht using 2
  ring

def tranche (k : Type) [Field k] (T : Quota) (i : ℕ) :=
  seriesSpace k (T.tiles i) (fun x => T.ceiling i-132140*x.degree)

instance finite_tranche : Module.Finite k (tranche k T i) := space_finite

theorem collect_physical :
    tranche k T i ≤ physical k (T.D-i) (T.W-4*i) (T.H-i) 132140 (T.ceiling i) := by
  intro F hF
  apply series_mem.mpr
  intro x hx
  obtain ⟨ha,hb⟩ := series_mem.mp hF x hx
  exact ⟨(mem_filter.mp ha).1,hb⟩

theorem collected (α β : k) (hF : F ∈ tranche k T i) :
    stamp α T.M i (tube α β F) ∈ pool α T := by
  rw [F.as_sum,map_sum,map_sum]
  exact Submodule.sum_mem _ fun x hx => mono_tile α β (series_mem.mp hF x hx).1 _
end Quota

end Pine71.Contact.Mix
end
end PartP16MixModel

section PartP16MixPick
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3600000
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

namespace Quota
variable {T : Quota}

abbrev Inputs (k : Type) [Field k] (T : Quota) :=
  ∀ i : Fin (T.N+1), ↥(tranche k T i.val)

theorem dimension (k : Type) [Field k] (T : Quota) :
    finrank k (Inputs k T) = ∑ i ∈ range (T.N+1),T.size i := by
  letI : ∀ i : Fin (T.N+1),Module.Free k ↥(tranche k T i.val) :=
    fun i => Module.Free.of_divisionRing k ↥(tranche k T i.val)
  letI : ∀ i : Fin (T.N+1),Module.Finite k ↥(tranche k T i.val) := fun _ => inferInstance
  unfold Inputs
  rw [Module.finrank_pi_fintype,←Fin.sum_univ_eq_sum_range T.size]
  exact sum_congr rfl fun _ _ => series_dim ..

def send (α β : k) (T : Quota) : Inputs k T →ₗ[k] Output α T.M :=
  ∑ i : Fin (T.N+1), (stamp α T.M i.val).comp ((transfer α β).comp
      ((tranche k T i.val).subtype.comp (LinearMap.proj i)))

theorem send_val (α β : k) (v : Inputs k T) (y : Form k) :
    send α β T v y = project α T.M (∑ i : Fin (T.N+1),
      (xx 3+lineX α*y)^i.val*tube α β (v i).val) := by
  rw [send,LinearMap.sum_apply,Finset.sum_apply,map_sum]
  exact sum_congr rfl fun _ _ => rfl

theorem sent (α β : k) (T : Quota) :
    (⊤ : Submodule k (Inputs k T)).map (send α β T) ≤ pool α T := by
  rintro _ ⟨v,_,rfl⟩
  rw [send,LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun i _ => collected α β (v i).property

theorem sent_bound (α β : k) (T : Quota) :
    finrank k ↥((⊤ : Submodule k (Inputs k T)).map (send α β T)) ≤ ∑ i ∈ range (T.N+1),T.bill i :=
  (Submodule.finrank_mono (sent α β T)).trans (bound _ _)

theorem interpolate {ι : Type} [Fintype ι] (pin msg : ι → k)
    (hn : Fintype.card ι = 262144)
    (surplus : 262144 * (∑ i ∈ range (T.N+1), T.bill i) < ∑ i ∈ range (T.N+1), T.size i) :
    ∃ V : Fin (T.N+1) → Form k, (∀ i : Fin (T.N+1),V i ∈ tranche k T i.val) ∧ (∃ i,V i ≠ 0) ∧
      ∀ a (y : Form k), lineX (pin a)^T.M ∣ ∑ i : Fin (T.N+1),
        (xx 3+lineX (pin a)*y)^i.val * tube (pin a) (msg a) (V i) := by
  by_contra he
  have hk (v : Inputs k T) (_ : v ∈ (⊤ : Submodule k (Inputs k T)))
      (hv : ∀ a,send (pin a) (msg a) T v = 0) : v ∈ (⊥ : Submodule k (Inputs k T)) := by
    refine (Submodule.mem_bot k).mpr ?_
    by_contra h₀
    apply he
    refine ⟨fun i => (v i).val,fun i => (v i).property,?_,?_⟩
    · by_contra! h
      exact h₀ (funext fun i => Subtype.ext (h i))
    intro a y
    have H := congrFun (hv a) y
    rwa [send_val,Pi.zero_apply,project_zero] at H
  let : ∀ a : ι, Module k (Output (pin a) T.M) :=
    fun a => inferInstanceAs (Module k (Output (pin a) T.M))
  have H := simultaneous (k:=k) (M:=Inputs k T) (V:=⊤) (W:=⊥) (I:=ι)
    (P:=fun a => Output (pin a) T.M) (fun a => send (pin a) (msg a) T) hk
  simp only [finrank_bot,Nat.add_zero,finrank_top,dimension] at H
  have ht := H.trans (sum_le_sum (fun a _ => sent_bound (pin a) (msg a) T))
  rw [sum_const,card_univ,hn,smul_eq_mul] at ht
  exact surplus.not_ge ht
end Quota

end Pine71.Contact.Mix
end
end PartP16MixPick

section PartP16MixTable
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3600000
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

namespace Quota
theorem tabulate (T : Quota) (i : ℕ) (A B : ℕ → ℕ)
    (ht : ∀ d : ℕ,d < (T.W-4*i)/3+1 →
      T.subrow i (T.area i) d = A d ∧ T.subrow i (T.cost i) d = B d) :
    T.size i = loop A ((T.W-4*i)/3+1) ∧ T.bill i = loop B ((T.W-4*i)/3+1) := by
  rw [←area_eq,←cost_eq]
  unfold rows
  rw [loop_eq,loop_eq,loop_eq,loop_eq]
  exact ⟨sum_congr rfl fun d hd => (ht _ (mem_range.mp hd)).1,
    sum_congr rfl fun d hd => (ht _ (mem_range.mp hd)).2⟩

def quartic : Quota := ⟨228,100,27,43,286,55,1,169⟩
def extra : Quota := ⟨97,46,12,21,122,25,8,72⟩
end Quota

end Pine71.Contact.Mix
end
end PartP16MixTable

section PartP16MixExtra0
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
def a0 (d : ℕ) := ([213060863180, 190074225740, 167989848140, 146861532400, 126743080540, 107688294580, 89750976540, 72984928440, 57443952300, 43181850140, 30252423980, 18709475840, 8606919500, 0, 0, 0] : List ℕ)[d]?.getD 0
def b0 (d : ℕ) := ([724816, 666169, 607935, 549830, 491690, 433471, 375278, 317322, 259920, 203495, 148578, 95820, 45994, 0, 0, 0] : List ℕ)[d]?.getD 0
def match0 (d : ℕ) : Prop := extra.subrow 0 (extra.area 0) d = a0 d ∧ extra.subrow 0 (extra.cost 0) d = b0 d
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
theorem layer0 : extra.size 0 = 1273348371320 ∧ extra.bill 0 = 4920318 := by
  have ht (d : ℕ) (hd : d < 16) : match0 d := by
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
  have hh := tabulate extra 0 a0 b0 ht
  rw [hh.1,hh.2]
  decide +kernel
end Quota.extra

end Pine71.Contact.Mix
end
end PartP16MixExtra0

section PartP16MixExtra1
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
def a1 (d : ℕ) := ([184556193880, 162447573520, 141323303500, 121237053700, 102640900060, 85200433700, 68969456640, 54001770900, 40351178500, 28071481460, 17216481800, 7840560720, 0, 0, 0] : List ℕ)[d]?.getD 0
def b1 (d : ℕ) := ([625981, 569072, 512268, 455411, 400270, 345321, 290807, 237077, 184586, 133895, 85679, 40736, 0, 0, 0] : List ℕ)[d]?.getD 0
def match1 (d : ℕ) : Prop := extra.subrow 1 (extra.area 1) d = a1 d ∧ extra.subrow 1 (extra.cost 1) d = b1 d
instance (d : ℕ) : Decidable (match1 d) := by unfold match1;infer_instance
private theorem row_1_0 : match1 0 := by decide +kernel
private theorem row_1_1 : match1 1 := by decide +kernel
private theorem row_1_2 : match1 2 := by decide +kernel
private theorem row_1_3 : match1 3 := by decide +kernel
private theorem row_1_4 : match1 4 := by decide +kernel
private theorem row_1_5 : match1 5 := by decide +kernel
private theorem row_1_6 : match1 6 := by decide +kernel
private theorem row_1_7 : match1 7 := by decide +kernel
private theorem row_1_8 : match1 8 := by decide +kernel
private theorem row_1_9 : match1 9 := by decide +kernel
private theorem row_1_10 : match1 10 := by decide +kernel
private theorem row_1_11 : match1 11 := by decide +kernel
private theorem row_1_12 : match1 12 := by decide +kernel
private theorem row_1_13 : match1 13 := by decide +kernel
private theorem row_1_14 : match1 14 := by decide +kernel
theorem layer1 : extra.size 1 = 1013856388380 ∧ extra.bill 1 = 3881103 := by
  have ht (d : ℕ) (hd : d < 15) : match1 d := by
    interval_cases d
    · exact row_1_0
    · exact row_1_1
    · exact row_1_2
    · exact row_1_3
    · exact row_1_4
    · exact row_1_5
    · exact row_1_6
    · exact row_1_7
    · exact row_1_8
    · exact row_1_9
    · exact row_1_10
    · exact row_1_11
    · exact row_1_12
    · exact row_1_13
    · exact row_1_14
  have hh := tabulate extra 1 a1 b1 ht
  rw [hh.1,hh.2]
  decide +kernel
end Quota.extra

end Pine71.Contact.Mix
end
end PartP16MixExtra1
