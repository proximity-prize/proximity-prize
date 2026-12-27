import ProximityPrize.SubmissionLower.DoubleUpper
set_option linter.all false
set_option Elab.async false

set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.DoubleCut
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



open Hinge (pool inside charge space)
def shadowC (H : Form k) (α β : k) (a w z q₀ m : ℕ) : Submodule k (Image α m) :=
  (cell k a w z q₀).map ((channel α β m).comp (LinearMap.mulLeft k H))

def modTestC (H : Form k) (α β : k) (a w z q₀ m : ℕ) :=
  (shadowC H α β a w z q₀ m).mkQ.comp (channel α β m)

theorem shadow_leC (hb : H ∈ cell k b u 2 r₀) (ha : b ≤ a) (hw : u ≤ w) (hz : 2 ≤ z) (hr : r₀≤q₀) :
    shadowC H α β (a-b) (w-u) (z-2) (q₀-r₀) m ≤ area α β a w z q₀ m := by
  rintro _ ⟨F,hF,rfl⟩
  refine ⟨H*F,?_,rfl⟩
  have hg := product hb hF
  rwa [Nat.add_sub_of_le ha,Nat.add_sub_of_le hw,Nat.add_sub_of_le hz,Nat.add_sub_of_le hr] at hg

theorem modTest_zeroC : modTestC H α β a w z q₀ m F = 0 ↔
    ∃ G ∈ cell k a w z q₀,lineX α^m ∣ tube α β (F-H*G) := by
  rw [modTestC,LinearMap.comp_apply,←LinearMap.mem_ker,Submodule.ker_mkQ]
  constructor
  · rintro ⟨G,hG,he⟩
    refine ⟨G,hG,?_⟩
    rw [←channel_zero,map_sub,sub_eq_zero]
    exact he.symm
  rintro ⟨G,hG,he⟩
  rw [←channel_zero,map_sub,sub_eq_zero] at he
  exact ⟨G,hG,he.symm⟩

theorem shadow_dimC (hp : Precision α β H j) (a w z q₀ m : ℕ) :
    finrank k (shadowC H α β a w z q₀ m) = finrank k (area α β a w z q₀ (m-j)) := by
  apply same_rank
  intro F
  change channel α β m (H*F) = 0 ↔ channel α β (m-j) F = 0
  rw [channel_zero,channel_zero,hp.cancel]

theorem modTest_boundC [CharP k 2130706433] (hb : H ∈ cell k b u 2 r₀) (ha : b ≤ a)
    (hw : u ≤ w) (hz : 2 ≤ z) (hr : r₀≤q₀) (hp : Precision α β H j) (hB : BalancedC (a-b) (w-u) (z-2) (q₀-r₀) n) (hm : m-j ≤ n)
    (P : Submodule k (Form k)) (hP : P ≤ cell k a w z q₀) :
    finrank k (P.map (modTestC H α β (a-b) (w-u) (z-2) (q₀-r₀) m)) + amount (a-b) (w-u) (z-2) (q₀-r₀) (m-j)
      ≤ amount a w z q₀ m := by
  let f := channel α β m
  let V := shadowC H α β (a-b) (w-u) (z-2) (q₀-r₀) m
  have hl : V ≤ (cell k a w z q₀).map f := shadow_leC hb ha hw hz hr
  have h₁ : Module.Finite k ((cell k a w z q₀).map f) := area_finite
  have hg := cut_domain _ f _ hl
  rw [show finrank k V = amount (a-b) (w-u) (z-2) (q₀-r₀) (m-j) from
    (shadow_dimC hp _ _ _ _ m).trans (hB.rank hm α β)] at hg
  have h₂ : Module.Finite k ((cell k a w z q₀).map (V.mkQ.comp f)) := by
    rw [Submodule.map_comp]
    infer_instance
  change finrank k (P.map (V.mkQ.comp f)) + _ ≤ _
  refine (Nat.add_le_add_right (Submodule.finrank_mono (Submodule.map_mono hP)) _).trans ?_
  exact hg.le.trans (area_bound ..)


end Aster71.DoubleCut
end
end
