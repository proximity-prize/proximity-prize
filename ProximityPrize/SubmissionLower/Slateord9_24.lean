import ProximityPrize.SubmissionLower.Slateord9_17
set_option Elab.async false
set_option linter.all false
-- TripleRise
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section TripleRise
set_option autoImplicit false
set_option maxHeartbeats 4000000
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


def iter (i : Coord) (n : ℕ) (H : Form k) : Form k := (pd i)^[n] H

@[simp] theorem iter_zero (i : Coord) (H : Form k) : iter i 0 H = H := rfl
theorem iter_next (i : Coord) (n : ℕ) (H : Form k) :
    iter i (n+1) H = iter i n (pd i H) := by rw [iter,Function.iterate_succ_apply];rfl
theorem iter_more (i : Coord) (n : ℕ) (H : Form k) :
    iter i (n+1) H = pd i (iter i n H) := by rw [iter,Function.iterate_succ_apply'];rfl

theorem iter_pd (i j : Coord) (n : ℕ) (H : Form k) :
    iter i n (pd j H) = pd j (iter i n H) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iter_more,ih,pderiv_comm i j,iter_more]

theorem iter_plus (i : Coord) (n : ℕ) (F G : Form k) :
    iter i n (F+G) = iter i n F + iter i n G := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iter_more,ih,map_add,iter_more,iter_more]

theorem iter_factor (i : Coord) (n : ℕ) (x : Polynomial k) (F : Form k) :
    iter i n (cc x*F) = cc x * iter i n F := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iter_more,ih,pderiv_C_mul,iter_more]

theorem iter_jet (n : ℕ) (H : Form k) :
    iter 0 (n+1) (tube α β H) =
      lineX α * iter 0 n (tube α β (pd 0 H)) + iter 0 n (tube α β (pd 1 H)) := by
  rw [iter_next,jet0,pow_one,iter_plus,lineX,iter_factor]

theorem iter_clean (i : Coord) (n : ℕ) (h : lineX α^m ∣ F) : lineX α^m ∣ iter i n F := by
  induction n with
  | zero => exact h
  | succ n ih => rw [iter_more];exact partial_local i ih

theorem index_lo (i : Coord) (ho : Raw.index H ≤ r) : Raw.index (pd i H) ≤ r - i.val :=
  (weightedTotalDegree_pderiv_le_sub Fin.val i H).trans (Nat.sub_le_sub_right ho _)

theorem rise (n r : ℕ) (H : Form k) (ho : Raw.index H ≤ r) :
    ∃ B : Form k, lineX α^r * iter 0 n (tube α β H) =
      lineX α^n * ((n.choose r : Form k) * tube α β (iter 0 (n-r) (iter 1 r H)) + lineX α * B) := by
  induction n generalizing r H with
  | zero =>
    cases r with
    | zero => exact ⟨0,by simp⟩
    | succ r => exact ⟨lineX α^r * tube α β H,by simp [pow_succ'];ring⟩
  | succ n ih =>
    have h0 : Raw.index (pd 0 H) ≤ r := index_lo 0 ho
    rw [iter_jet]
    cases r with
    | zero =>
      have h1 : pd 1 H = 0 := gone (show Raw.index H < (1:Coord).val by exact lt_of_le_of_lt ho (by decide))
      obtain ⟨B,hB⟩ := ih 0 _ h0
      have he : iter 0 n (0:Form k) = 0 := by
        clear ih hB
        induction n with
        | zero => rfl
        | succ n ih => rw [iter_more,ih,map_zero]
      refine ⟨B,?_⟩
      simp only [h1,map_zero,he,Nat.choose_zero_right,Nat.cast_one,iter_zero,Nat.sub_zero,pow_zero,
        one_mul,add_zero] at hB ⊢
      rw [hB,iter_next,pow_succ']
      ring
    | succ r =>
      have h1 : Raw.index (pd 1 H) ≤ r := (index_lo 1 ho).trans (by simp)
      obtain ⟨B,hB⟩ := ih (r+1) _ h0
      obtain ⟨C',hC⟩ := ih r _ h1
      refine ⟨B+C',?_⟩
      rw [mul_add,show lineX α^(r+1)*(lineX α * iter 0 n (tube α β (pd 0 H))) =
        lineX α * (lineX α^(r+1)*iter 0 n (tube α β (pd 0 H))) by ring,
        hB,pow_succ' (lineX α) r,mul_assoc,hC,
        Nat.choose_succ_succ,Nat.cast_add,Nat.succ_sub_succ_eq_sub,iter_next 1 r H]
      rw [iter_pd 1 0 (r+1) H,iter_next 1 r H,←iter_next 0]
      by_cases hl : r<n
      · rw [show n-(r+1)+1 = n-r by omega,pow_succ' (lineX α) n]
        ring
      rw [Nat.choose_eq_zero_of_lt (show n<r+1 by omega),Nat.cast_zero,pow_succ' (lineX α) n]
      ring

end Triple
end Aster71.Contact
end
end TripleRise

section QuadHead
set_option autoImplicit false
set_option maxHeartbeats 1400000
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


theorem zero4 (i j q z : Coord) (hw : Raw.index H ≤ 6)
    (hp : 6 < i.val+j.val+q.val+z.val) (hl : 0 < i.val) :
    pd i (pd j (pd q (pd z H))) = 0 := by
  apply gone
  have h := index_lo j (index_lo q (index_lo z hw))
  exact h.trans_lt (by omega)

def fourth (H : Form k) : Form k :=
   24 * pd 1 (pd 1 (pd 2 (pd 2 (H)))) +
   32 * pd 0 (pd 2 (pd 2 (pd 2 (H)))) +
   24 * pd 1 (pd 1 (pd 1 (pd 3 (H)))) +
   288 * pd 0 (pd 1 (pd 2 (pd 3 (H)))) +
   216 * pd 0 (pd 0 (pd 3 (pd 3 (H))))

theorem fourth_identity (hw : Raw.index H ≤ 6) :
    lineX α^3 * tube α β (fourth H) =
    6 * lineX α^3 * pd 0 (pd 0 (pd 1 (pd 1 (tube α β H))))
    + 4 * lineX α^3 * pd 0 (pd 0 (pd 0 (pd 2 (tube α β H))))
    - 12 * lineX α^2 * pd 0 (pd 1 (pd 1 (pd 1 (tube α β H))))
    - 36 * lineX α^2 * pd 0 (pd 0 (pd 1 (pd 2 (tube α β H))))
    - 4 * lineX α^2 * pd 0 (pd 0 (pd 0 (pd 3 (tube α β H))))
    + 3 * lineX α * pd 1 (pd 1 (pd 1 (pd 1 (tube α β H))))
    + 36 * lineX α * pd 0 (pd 1 (pd 1 (pd 2 (tube α β H))))
    + 18 * lineX α * pd 0 (pd 0 (pd 2 (pd 2 (tube α β H))))
    + 24 * lineX α * pd 0 (pd 0 (pd 1 (pd 3 (tube α β H))))
    - 4 * pd 1 (pd 1 (pd 1 (pd 2 (tube α β H))))
    - 12 * pd 0 (pd 1 (pd 2 (pd 2 (tube α β H))))
    - 12 * pd 0 (pd 1 (pd 1 (pd 3 (tube α β H))))
    - 12 * pd 0 (pd 0 (pd 2 (pd 3 (tube α β H))))
    + lineX α^9 * tube α β (pd 0 (pd 0 (pd 0 (pd 0 (H))))) := by
  have z0133 := zero3 1 3 3 hw (by decide)
  have z0223 := zero3 2 2 3 hw (by decide)
  have z0233 := zero3 2 3 3 hw (by decide)
  have z1123 := zero4 1 1 2 3 hw (by decide) (by decide)
  have z1133 := zero4 1 1 3 3 hw (by decide) (by decide)
  have z1222 := zero4 1 2 2 2 hw (by decide) (by decide)
  have z1223 := zero4 1 2 2 3 hw (by decide) (by decide)
  have z1233 := zero4 1 2 3 3 hw (by decide) (by decide)
  have z2222 := zero4 2 2 2 2 hw (by decide) (by decide)
  have z2223 := zero4 2 2 2 3 hw (by decide) (by decide)
  simp only [fourth,map_neg,map_add,map_mul,map_ofNat,jet0,jet1,jet2,jet3,pderiv_mul,
    numeral,lp,l1,zero_mul,add_zero,zero_add,pderiv_comm,map_zero,z0133,z0223,z0233,z1123,z1133,z1222,z1223,z1233,z2222,z2223]
  ring1

theorem fourth_drop (hw : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H) :
    lineX α^(min m 9 - 3) ∣ tube α β (fourth H) := by
  refine cancel_line (m:=min m 9) (w:=3) ?_
  rw [fourth_identity hw]
  have h' := dvd_trans (pow_dvd_pow (lineX α) (min_le_left m 9)) h
  have ht (i j l o : Coord) (s : Form k) :
      lineX α^(min m 9) ∣ s * pd i (pd j (pd l (pd o (tube α β H)))) :=
    dvd_mul_of_dvd_right (partial_local _ (partial_local _ (partial_local _ (partial_local _ h')))) _
  exact dvd_add (dvd_sub (dvd_sub (dvd_sub (dvd_sub (dvd_add (dvd_add (dvd_add (dvd_add (dvd_sub (dvd_sub (dvd_sub (dvd_add (ht 0 0 1 1 _) (ht 0 0 0 2 _)) (ht 0 1 1 1 _)) (ht 0 0 1 2 _)) (ht 0 0 0 3 _)) (ht 1 1 1 1 _)) (ht 0 1 1 2 _)) (ht 0 0 2 2 _)) (ht 0 0 1 3 _)) (ht 1 1 1 2 _)) (ht 0 1 2 2 _)) (ht 0 1 1 3 _)) (ht 0 0 2 3 _))
    (dvd_trans (pow_dvd_pow (lineX α) (min_le_right m 9)) (dvd_mul_right ..))

end Triple
end Aster71.Contact
end
end QuadHead
