-- QuadEdge
import ProximityPrize.SubmissionLower.Slateord9_3
import ProximityPrize.SubmissionLower.Slateord9_24
set_option Elab.async false
set_option linter.all false

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv


variable [CharP k 2130706433]

theorem edge_four (h : lineX α^m ∣ tube α β H) (hm : n+2 ≤ m) (hn : n+4≤14)
    (ho : Raw.index H ≤ 6) :
    Sharp α β (pd 2 (pd 2 H)) 2 (n+2) ∧
      Sharp α β (pd 3 H) 3 (n+3) := by
  have s11_ : Back α (pd 1 (pd 1 (tube α β (H)))) 2 (n+2) := front (r:=2) (n:=(n+2)) (partial_local 1 (partial_local 1 h)) (by omega)
  have s_ : Sharp α β (H) 6 (n+4) := front (r:=6) (n:=(n+4)) h (by omega)
  have s_0 : Sharp α β (pd 0 (H)) 6 (n+3) := Sharp.down (n:=(n+3)) (r:=6) s_ ho (by omega)
  have s_00 : Sharp α β (pd 0 (pd 0 (H))) 6 (n+2) := Sharp.down (n:=(n+2)) (r:=6) s_0 ((index_lo 0 ho).trans (by decide : 6 - (0:Coord).val ≤ 6)) (by omega)
  have s1_ : Back α (pd 1 (tube α β (H))) 4 (n+3) := front (r:=4) (n:=(n+3)) (partial_local 1 h) (by omega)
  have s_2 : Sharp α β (pd 2 (H)) 4 (n+3) := back2_ (r:=4) (n:=(n+3)) s1_ s_0
  have s_02 : Sharp α β (pd 0 (pd 2 (H))) 4 (n+2) := Sharp.down (n:=(n+2)) (r:=4) s_2 ((index_lo 2 ho).trans (by decide : 6 - (2:Coord).val ≤ 4)) (by omega)
  have s_20 : Sharp α β (pd 2 (pd 0 (H))) 4 (n+2) := by rw [pderiv_comm 2 0 (H)];exact s_02
  have s1_0 : Back α (pd 1 (tube α β (pd 0 (H)))) 4 (n+2) := merge2 (r:=4) (n:=(n+2)) s_00 s_20
  have s1_2 : Back α (pd 1 (tube α β (pd 2 (H)))) 2 (n+2) := back2_1 (r:=2) (n:=(n+2)) s11_ s1_0
  have s_22 : Sharp α β (pd 2 (pd 2 (H))) 2 (n+2) := back2_ (r:=2) (n:=(n+2)) s1_2 s_02
  have s2_ : Back α (pd 2 (tube α β (H))) 3 (n+3) := front (r:=3) (n:=(n+3)) (partial_local 2 h) (by omega)
  have s_3 : Sharp α β (pd 3 (H)) 3 (n+3) := back3_ (r:=3) (n:=(n+3)) s2_ s_0
  exact ⟨s_22,s_3⟩

theorem fourth_extract (h : lineX α^m ∣ tube α β H) (hm : n+2 ≤ m) (hn : n+4≤14)
    (ho : Raw.index H ≤ 6) (hz : fourth H = 0) :
    lineX α ∣ tube α β (iter 0 (n+2) (pd 3 (pd 3 H))) := by
  obtain ⟨ha,hb⟩ := edge_four h hm hn ho
  obtain ⟨hc,hd⟩ := edge (n:=n+1) h hm hn ho
  have h₂ : Raw.index (pd 2 H) ≤ 4 := index_lo 2 ho
  have h₂₂ : Raw.index (pd 2 (pd 2 H)) ≤ 2 := index_lo 2 h₂
  have h₂₂₂ : Raw.index (pd 2 (pd 2 (pd 2 H))) ≤ 0 := index_lo 2 h₂₂
  have h₃ : Raw.index (pd 3 H) ≤ 3 := index_lo 3 ho
  have h₂₃ : Raw.index (pd 2 (pd 3 H)) ≤ 1 := index_lo 2 h₃
  have ea := (at_top h₂₂ (show n+2≤14 by omega) (by omega)).mp (ha _ le_rfl)
  have eb := (at_top h₃ (show n+3≤14 by omega) (by omega)).mp (hb _ le_rfl)
  have ec := (at_top h₂₂₂ (show n+1≤14 by omega) (by omega)).mp (hc _ le_rfl)
  have ed := (at_top h₂₃ (show n+1+1≤14 by omega) (by omega)).mp (hd _ le_rfl)
  rw [Nat.add_sub_cancel] at ea eb ed
  rw [Nat.sub_zero,iter_zero] at ec
  rw [fourth] at hz
  have eq := congrArg (fun P : Form k => tube α β (iter 0 n P)) hz
  simp only [iter_plus,iter_scalar,iter_null,map_zero,map_add,map_mul,map_ofNat,←iter_next 0] at eq
  apply strip_unit (small_unit (n:=216) (by decide) (by decide))
  rw [Nat.cast_ofNat,eq_neg_of_add_eq_zero_right eq]
  exact dvd_neg.mpr (dvd_add (dvd_add (dvd_add
    (dvd_mul_of_dvd_right ea _) (dvd_mul_of_dvd_right ec _))
    (dvd_mul_of_dvd_right eb _)) (dvd_mul_of_dvd_right ed _))

theorem fourth_flat (h : lineX α^m ∣ tube α β H) (hm : n≤m) (hm₄ : 4≤m)
    (hn : n+2≤14) (ho : Raw.index H ≤ 6) (hz : fourth H=0)
    (hd : (pd 3 (pd 3 H)).totalDegree ≤ n) :
    lineX α ∣ pd 3 (pd 3 H) := by
  have hr : Raw.index (pd 3 (pd 3 H)) ≤ 0 := index_lo 3 (index_lo 3 ho)
  rw [←pow_one (lineX α)]
  apply lift_dvd (β:=β) hr hd (by omega)
  intro j hj
  rw [pow_one]
  by_cases he : j<2
  · have ht := (at_top hr (show j≤14 by omega) (Nat.zero_le j)).mp
      (from_order (partial_drop (partial_drop h)) (by omega))
    simpa only [Nat.sub_zero,iter_zero] using ht
  obtain ⟨i,rfl⟩ : ∃ i, j=i+2 := ⟨j-2,by omega⟩
  exact fourth_extract h (hj.trans hm) (by omega) ho hz

end Triple
end Aster71.Contact
end
