import ProximityPrize.SubmissionLower.P16LinearGraph
import ProximityPrize.SubmissionLower.P16Slateord6_19

set_option linter.all false
set_option Elab.async false

section UnitSlateord9_17
-- TripleChain

set_option autoImplicit false

section TripleChain
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv


theorem gone {i : Coord} (h : weightedTotalDegree Fin.val H < i.val) : pd i H = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro hx
  obtain ⟨x,hx,hi⟩ := (mem_vars_iff_mem_support _).mp hx
  have he := Finset.le_sup (f:=Finsupp.weight Fin.val) hx
  have he' : Finsupp.weight Fin.val x < i.val := lt_of_le_of_lt he h
  change Contact.ord x < i.val at he'
  rw [Contact.ord_eq] at he'
  rw [Finsupp.mem_support_iff] at hi
  fin_cases i <;> simp at hi he' <;> omega

theorem zero3 (i j q : Coord) (hw : Raw.index H ≤ 6) (hp : 6 < i.val+j.val+q.val) :
    pd i (pd j (pd q H)) = 0 := by
  apply gone
  have h := (weightedTotalDegree_pderiv_le_sub Fin.val j (pd q H)).trans
    (Nat.sub_le_sub_right ((weightedTotalDegree_pderiv_le_sub Fin.val q H).trans
      (Nat.sub_le_sub_right hw _)) _)
  exact h.trans_lt (by omega)

theorem lp (i : Coord) (n : ℕ) : pd i (lineX α^n) = 0 := by
  rw [lineX,←map_pow,pderiv_C]
theorem l1 (i : Coord) : pd i (lineX α) = 0 := by rw [lineX,pderiv_C]
theorem numeral (i : Coord) (n : ℕ) [n.AtLeastTwo] : pd i (ofNat(n):Form k) = 0 := by
  rw [←map_ofNat cc,pderiv_C]

theorem jet0_var (i : Coord) :
    pd 0 (tube α β (xx i)) = lineX α^1 * tube α β (pd 0 (xx i)) + tube α β (pd 1 (xx i)) := by
  fin_cases i <;> simp [tube_X,lead,lineX,pderiv_X,numeral] <;> ring

theorem jet0 (P : Form k) :
    pd 0 (tube α β P) = lineX α^1 * tube α β (pd 0 P) + tube α β (pd 1 P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add F G hf hg =>
    simp only [map_add]
    rw [hf,hg]
    ring
  | mul_X F i hf =>
    simp only [map_mul,pderiv_mul,map_add]
    rw [hf,jet0_var]
    ring

theorem jet1_var (i : Coord) :
    pd 1 (tube α β (xx i)) = lineX α^2 * tube α β (pd 0 (xx i)) + (-2)*tube α β (pd 2 (xx i)) := by
  fin_cases i <;> simp [tube_X,lead,lineX,pderiv_X,numeral] <;> ring

theorem jet1 (P : Form k) :
    pd 1 (tube α β P) = lineX α^2 * tube α β (pd 0 P) + (-2)*tube α β (pd 2 P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add F G hf hg =>
    simp only [map_add]
    rw [hf,hg]
    ring
  | mul_X F i hf =>
    simp only [map_mul,pderiv_mul,map_add]
    rw [hf,jet1_var]
    ring

theorem jet2_var (i : Coord) :
    pd 2 (tube α β (xx i)) = lineX α^3 * tube α β (pd 0 (xx i)) + 6*tube α β (pd 3 (xx i)) := by
  fin_cases i <;> simp [tube_X,lead,lineX,pderiv_X,numeral] <;> ring

theorem jet2 (P : Form k) :
    pd 2 (tube α β P) = lineX α^3 * tube α β (pd 0 P) + 6*tube α β (pd 3 P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add F G hf hg =>
    simp only [map_add]
    rw [hf,hg]
    ring
  | mul_X F i hf =>
    simp only [map_mul,pderiv_mul,map_add]
    rw [hf,jet2_var]
    ring

theorem jet3_var (i : Coord) :
    pd 3 (tube α β (xx i)) = lineX α^4 * tube α β (pd 0 (xx i)) := by
  fin_cases i <;> simp [tube_X,lead,lineX,pderiv_X,numeral] <;> ring

theorem jet3 (P : Form k) :
    pd 3 (tube α β P) = lineX α^4 * tube α β (pd 0 P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add F G hf hg =>
    simp only [map_add]
    rw [hf,hg]
    ring
  | mul_X F i hf =>
    simp only [map_mul,pderiv_mul,map_add]
    rw [hf,jet3_var]
    ring


end Triple
end Pine71.Contact
end
end TripleChain

section TripleCrest
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv


/-- This linear combination uses all third derivatives of jet weight six. -/
def crest (H : Form k) : Form k :=
  -(8 * pd 2 (pd 2 (pd 2 H)) + 72 * pd 1 (pd 2 (pd 3 H)) + 108 * pd 0 (pd 3 (pd 3 H)))

theorem crest_identity (hw : Raw.index H ≤ 6) :
    lineX α^2 * tube α β (crest H) =
    lineX α^2 * pd 1 (pd 1 (pd 1 (tube α β H)))
    + 6 * lineX α^2 * pd 0 (pd 1 (pd 2 (tube α β H)))
    - 6 * lineX α * pd 1 (pd 1 (pd 2 (tube α β H)))
    - 6 * lineX α * pd 0 (pd 2 (pd 2 (tube α β H)))
    - 6 * lineX α * pd 0 (pd 1 (pd 3 (tube α β H)))
    + 3 * pd 1 (pd 2 (pd 2 (tube α β H)))
    + 3 * pd 1 (pd 1 (pd 3 (tube α β H)))
    + 6 * pd 0 (pd 2 (pd 3 (tube α β H)))
    - lineX α^8 * tube α β (pd 0 (pd 0 (pd 0 H))) := by
  have h1 := zero3 1 3 3 hw (by decide)
  have h2 := zero3 2 2 3 hw (by decide)
  have h3 := zero3 2 3 3 hw (by decide)
  simp only [crest,map_neg,map_add,map_mul,map_ofNat,jet0,jet1,jet2,jet3,pderiv_mul,
    numeral,lp,l1,zero_mul,add_zero,zero_add,pderiv_comm,h1,h2,h3,map_zero]
  ring1

theorem crest_drop (hw : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H) :
    lineX α^(min m 8 - 2) ∣ tube α β (crest H) := by
  refine cancel_line (m:=min m 8) (w:=2) ?_
  rw [crest_identity hw]
  have h' := dvd_trans (pow_dvd_pow (lineX α) (min_le_left m 8)) h
  have hz (i j l : Coord) : lineX α^(min m 8) ∣ pd i (pd j (pd l (tube α β H))) :=
    partial_local _ (partial_local _ (partial_local _ h'))
  have ht (a b c : Coord) (s : Form k) :
      lineX α^(min m 8) ∣ s * pd a (pd b (pd c (tube α β H))) :=
    dvd_mul_of_dvd_right (hz _ _ _) _
  have hs (a b c : Coord) (s t : Form k) :
      lineX α^(min m 8) ∣ s * t * pd a (pd b (pd c (tube α β H))) := ht _ _ _ _
  exact dvd_sub (dvd_add (dvd_add (dvd_add (dvd_sub (dvd_sub (dvd_sub (dvd_add
    (ht 1 1 1 _) (hs 0 1 2 _ _)) (hs 1 1 2 _ _)) (hs 0 2 2 _ _)) (hs 0 1 3 _ _))
    (ht 1 2 2 _)) (ht 1 1 3 _)) (ht 0 2 3 _))
    (dvd_trans (pow_dvd_pow (lineX α) (min_le_right m 8)) (dvd_mul_right ..))

end Triple
end Pine71.Contact
end
end TripleCrest
end UnitSlateord9_17

section UnitSlateord9_24
-- TripleRise

set_option autoImplicit false

section TripleRise
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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
end Pine71.Contact
end
end TripleRise

section QuadHead
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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
end Pine71.Contact
end
end QuadHead
end UnitSlateord9_24

section UnitSlateord9_23
-- TriplePeak

set_option autoImplicit false

section TriplePeak
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv


/-- Leading coefficients of the repeated horizontal derivatives vanish. -/
def Sharp (α β : k) (F : Form k) (r N : ℕ) :=
  ∀ n ≤ N, lineX α^(n+1) ∣ lineX α^r * iter 0 n (tube α β F)

theorem from_order (h : lineX α^m ∣ F) (hl : n < m+r) :
    lineX α^(n+1) ∣ lineX α^r * iter 0 n F := by
  apply dvd_trans (pow_dvd_pow (lineX α) (show n+1 ≤ r+m by omega))
  rw [pow_add]
  exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ h)

theorem ready (h : lineX α^m ∣ tube α β H) (hl : n < m+r) : Sharp α β H r n :=
  fun _ hi => from_order h (lt_of_le_of_lt hi hl)

variable [CharP k 2130706433]

theorem small_unit (hp : 0 < n) (hc : n < 2130706433) : IsUnit (n : Form k) := by
  have hh : (n:k) ≠ 0 := (CharP.cast_eq_zero_iff k 2130706433 n).not.mpr
    (Nat.not_dvd_of_pos_of_lt hp hc)
  simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr hh).map ((cc).comp Polynomial.C)

theorem strip_unit (hu : IsUnit F) (h : H ∣ F * G) : H ∣ G := by
  obtain ⟨q,hq⟩ := hu.exists_left_inv
  have ht := dvd_mul_of_dvd_right h q
  rwa [←mul_assoc,hq,one_mul] at ht

theorem at_top (hr : Raw.index H ≤ r) (hn : n≤14) (hi : r≤n) :
    lineX α^(n+1) ∣ lineX α^r * iter 0 n (tube α β H) ↔
    lineX α ∣ tube α β (iter 0 (n-r) (iter 1 r H)) := by
  obtain ⟨B,hB⟩ := rise (α:=α) (β:=β) n r H hr
  rw [hB,pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ (lineX_ne _))]
  have hh : IsUnit (n.choose r : Form k) :=
    small_unit (Nat.choose_pos hi) ((Nat.choose_le_two_pow n r).trans_lt
      ((Nat.pow_le_pow_right (by decide) hn).trans_lt (by decide)))
  constructor
  · intro h
    exact strip_unit hh ((dvd_add_left (dvd_mul_right _ B)).mp h)
  · intro h
    exact dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_right ..)

theorem Sharp.down (hh : Sharp α β H r (n+1)) (hr : Raw.index H ≤ r) (hn : n+1≤14) :
    Sharp α β (pd 0 H) r n := by
  intro a ha
  by_cases h : r≤a
  · have hx : Raw.index (pd 0 H) ≤ r := index_lo 0 hr
    apply (at_top hx (by omega) h).mpr
    have h₀ := (at_top hr (show a+1≤14 by omega) (show r≤a+1 by omega)).mp
      (hh (a+1) (by omega))
    rw [show a+1-r=a-r+1 by omega,iter_next] at h₀
    rwa [iter_pd]
  exact dvd_trans (pow_dvd_pow _ (show a+1 ≤ r by omega)) (dvd_mul_right ..)

theorem Sharp.smaller (hh : Sharp α β H r n) (hl : m≤n) : Sharp α β H r m :=
  fun a ha => hh a (ha.trans hl)

end Triple
end Pine71.Contact
end
end TriplePeak

section TripleBack
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv


def Back (α : k) (F : Form k) (r n : ℕ) :=
  ∀ a ≤ n, lineX α^(a+1) ∣ lineX α^r * iter 0 a F

variable [CharP k 2130706433]
theorem Back.trim {u : Polynomial k} (hu : IsUnit (cc u))
    (h : Back α (lineX α^q * F + cc u * G) r n)
    (hf : Back α F (r+q) n) : Back α G r n := by
  intro a ha
  have h₀ := h a ha
  rw [iter_plus,iter_factor,show lineX α^q=cc ((localX α)^q) by rw [lineX,map_pow],
    iter_factor,map_pow,←lineX,mul_add,←mul_assoc,←pow_add,mul_left_comm _ (cc u)] at h₀
  exact strip_unit hu ((dvd_add_right (hf a ha)).mp h₀)


theorem back2_ (h : Back α (pd 1 (tube α β (H))) r n)
    (h₀ : Back α (tube α β (pd 0 (H))) (r+2) n) :
    Back α (tube α β (pd 2 (H))) r n := by
  have hu : IsUnit (cc (-2)) := by
    rw [map_neg,map_ofNat]
    exact (show IsUnit (2:Form k) from by simpa using small_unit (k:=k) (n:=2) (by decide) (by decide)).neg
  refine Back.trim hu ?_ h₀
  rw [show lineX α^2 * (tube α β (pd 0 (H))) + cc (-2) * (tube α β (pd 2 (H))) =
        pd 1 (tube α β (H)) by
    simp only [jet1,map_neg,map_ofNat,pderiv_mul,map_add,numeral,
       map_neg,lp,neg_zero,zero_mul,zero_add]]
  exact h

theorem back2_1 (h : Back α (pd 1 (pd 1 (tube α β (H)))) r n)
    (h₀ : Back α (pd 1 (tube α β (pd 0 (H)))) (r+2) n) :
    Back α (pd 1 (tube α β (pd 2 (H)))) r n := by
  have hu : IsUnit (cc (-2)) := by
    rw [map_neg,map_ofNat]
    exact (show IsUnit (2:Form k) from by simpa using small_unit (k:=k) (n:=2) (by decide) (by decide)).neg
  refine Back.trim hu ?_ h₀
  rw [show lineX α^2 * (pd 1 (tube α β (pd 0 (H)))) + cc (-2) * (pd 1 (tube α β (pd 2 (H)))) =
        pd 1 (pd 1 (tube α β (H))) by
    simp only [jet1,map_neg,map_ofNat,pderiv_mul,map_add,numeral,
       map_neg,lp,neg_zero,zero_mul,zero_add]]
  exact h

theorem back2_11 (h : Back α (pd 1 (pd 1 (pd 1 (tube α β (H))))) r n)
    (h₀ : Back α (pd 1 (pd 1 (tube α β (pd 0 (H))))) (r+2) n) :
    Back α (pd 1 (pd 1 (tube α β (pd 2 (H))))) r n := by
  have hu : IsUnit (cc (-2)) := by
    rw [map_neg,map_ofNat]
    exact (show IsUnit (2:Form k) from by simpa using small_unit (k:=k) (n:=2) (by decide) (by decide)).neg
  refine Back.trim hu ?_ h₀
  rw [show lineX α^2 * (pd 1 (pd 1 (tube α β (pd 0 (H))))) + cc (-2) * (pd 1 (pd 1 (tube α β (pd 2 (H))))) =
        pd 1 (pd 1 (pd 1 (tube α β (H)))) by
    simp only [jet1,map_neg,map_ofNat,pderiv_mul,map_add,numeral,
       map_neg,lp,neg_zero,zero_mul,zero_add]]
  exact h

theorem back3_ (h : Back α (pd 2 (tube α β (H))) r n)
    (h₀ : Back α (tube α β (pd 0 (H))) (r+3) n) :
    Back α (tube α β (pd 3 (H))) r n := by
  have hu : IsUnit (cc (6)) := by
    rw [map_ofNat]
    exact six_unit (cc)
  refine Back.trim hu ?_ h₀
  rw [show lineX α^3 * (tube α β (pd 0 (H))) + cc (6) * (tube α β (pd 3 (H))) =
        pd 2 (tube α β (H)) by
    simp only [jet2,map_ofNat,pderiv_mul,map_add,numeral,
       map_neg,lp,neg_zero,zero_mul,zero_add]]
  exact h

theorem back3_1 (h : Back α (pd 1 (pd 2 (tube α β (H)))) r n)
    (h₀ : Back α (pd 1 (tube α β (pd 0 (H)))) (r+3) n) :
    Back α (pd 1 (tube α β (pd 3 (H)))) r n := by
  have hu : IsUnit (cc (6)) := by
    rw [map_ofNat]
    exact six_unit (cc)
  refine Back.trim hu ?_ h₀
  rw [show lineX α^3 * (pd 1 (tube α β (pd 0 (H)))) + cc (6) * (pd 1 (tube α β (pd 3 (H)))) =
        pd 1 (pd 2 (tube α β (H))) by
    simp only [jet2,map_ofNat,pderiv_mul,map_add,numeral,
       map_neg,lp,neg_zero,zero_mul,zero_add]]
  exact h

end Triple
end Pine71.Contact
end
end TripleBack

section TripleEdge
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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

theorem front (h : lineX α^m ∣ F) (hl : n < m+r) : Back α F r n :=
  fun _ hi => from_order h (lt_of_le_of_lt hi hl)

theorem Back.join {v : Polynomial k}
    (hf : Back α F (r+q) n) (hg : Back α G r n) :
    Back α (lineX α^q * F + cc v * G) r n := by
  intro a ha
  rw [iter_plus,iter_factor,show lineX α^q=cc ((localX α)^q) by rw [lineX,map_pow],
    iter_factor,map_pow,←lineX,mul_add,←mul_assoc,←pow_add,mul_left_comm _ (cc v)]
  exact dvd_add (hf a ha) (dvd_mul_of_dvd_right (hg a ha) (cc v))

theorem merge2 (h₀ : Back α (tube α β (pd 0 H)) (r+2) n)
    (h₂ : Back α (tube α β (pd 2 H)) r n) :
    Back α (pd 1 (tube α β H)) r n := by
  simpa only [jet1,map_neg,map_ofNat] using Back.join (v:= -2) h₀ h₂

theorem merge2_1 (h₀ : Back α (pd 1 (tube α β (pd 0 H))) (r+2) n)
    (h₂ : Back α (pd 1 (tube α β (pd 2 H))) r n) :
    Back α (pd 1 (pd 1 (tube α β H))) r n := by
  simpa only [jet1,map_neg,map_ofNat,pderiv_mul,map_add,numeral,lp,neg_zero,zero_mul,zero_add]
    using Back.join (v:= -2) h₀ h₂

theorem edge (h : lineX α^m ∣ tube α β H) (hm : n+1 ≤ m) (hn : n+3≤14)
    (ho : Raw.index H ≤ 6) :
    Sharp α β (pd 2 (pd 2 (pd 2 H))) 0 n ∧
    Sharp α β (pd 2 (pd 3 H)) 1 (n+1) := by
  have s111_ : Back α (pd 1 (pd 1 (pd 1 (tube α β (H))))) 0 n := front (r:=0) (n:=n) (partial_local 1 (partial_local 1 (partial_local 1 h))) (by omega)
  have s_ : Sharp α β (H) 6 (n+3) := front (r:=6) (n:=(n+3)) h (by omega)
  have s_0 : Sharp α β (pd 0 (H)) 6 (n+2) := Sharp.down (n:=(n+2)) (r:=6) s_ ho (by omega)
  have s_00 : Sharp α β (pd 0 (pd 0 (H))) 6 (n+1) := Sharp.down (n:=(n+1)) (r:=6) s_0 ((index_lo 0 ho).trans (by decide : 6 - (0:Coord).val ≤ 6)) (by omega)
  have s_000 : Sharp α β (pd 0 (pd 0 (pd 0 (H)))) 6 n := Sharp.down (n:=n) (r:=6) s_00 ((index_lo 0 ((index_lo 0 ho).trans (by decide : 6 - (0:Coord).val ≤ 6))).trans (by decide : 6 - (0:Coord).val ≤ 6)) (by omega)
  have s1_ : Back α (pd 1 (tube α β (H))) 4 (n+2) := front (r:=4) (n:=(n+2)) (partial_local 1 h) (by omega)
  have s_2 : Sharp α β (pd 2 (H)) 4 (n+2) := back2_ (r:=4) (n:=(n+2)) s1_ s_0
  have s_02 : Sharp α β (pd 0 (pd 2 (H))) 4 (n+1) := Sharp.down (n:=(n+1)) (r:=4) s_2 ((index_lo 2 ho).trans (by decide : 6 - (2:Coord).val ≤ 4)) (by omega)
  have s_20 : Sharp α β (pd 2 (pd 0 (H))) 4 (n+1) := by rw [pderiv_comm 2 0 (H)];exact s_02
  have s_020 : Sharp α β (pd 0 (pd 2 (pd 0 (H)))) 4 n := Sharp.down (n:=n) (r:=4) s_20 ((index_lo 2 ((index_lo 0 ho).trans (by decide : 6 - (0:Coord).val ≤ 6))).trans (by decide : 6 - (2:Coord).val ≤ 4)) (by omega)
  have s_200 : Sharp α β (pd 2 (pd 0 (pd 0 (H)))) 4 n := by rw [pderiv_comm 2 0 (pd 0 (H))];exact s_020
  have s1_00 : Back α (pd 1 (tube α β (pd 0 (pd 0 (H))))) 4 n := merge2 (r:=4) (n:=n) s_000 s_200
  have s_002 : Sharp α β (pd 0 (pd 0 (pd 2 (H)))) 4 n := Sharp.down (n:=n) (r:=4) s_02 ((index_lo 0 ((index_lo 2 ho).trans (by decide : 6 - (2:Coord).val ≤ 4))).trans (by decide : 4 - (0:Coord).val ≤ 4)) (by omega)
  have s11_ : Back α (pd 1 (pd 1 (tube α β (H)))) 2 (n+1) := front (r:=2) (n:=(n+1)) (partial_local 1 (partial_local 1 h)) (by omega)
  have s1_0 : Back α (pd 1 (tube α β (pd 0 (H)))) 4 (n+1) := merge2 (r:=4) (n:=(n+1)) s_00 s_20
  have s1_2 : Back α (pd 1 (tube α β (pd 2 (H)))) 2 (n+1) := back2_1 (r:=2) (n:=(n+1)) s11_ s1_0
  have s_22 : Sharp α β (pd 2 (pd 2 (H))) 2 (n+1) := back2_ (r:=2) (n:=(n+1)) s1_2 s_02
  have s_022 : Sharp α β (pd 0 (pd 2 (pd 2 (H)))) 2 n := Sharp.down (n:=n) (r:=2) s_22 ((index_lo 2 ((index_lo 2 ho).trans (by decide : 6 - (2:Coord).val ≤ 4))).trans (by decide : 4 - (2:Coord).val ≤ 2)) (by omega)
  have s_202 : Sharp α β (pd 2 (pd 0 (pd 2 (H)))) 2 n := by rw [pderiv_comm 2 0 (pd 2 (H))];exact s_022
  have s1_02 : Back α (pd 1 (tube α β (pd 0 (pd 2 (H))))) 2 n := merge2 (r:=2) (n:=n) s_002 s_202
  have s1_20 : Back α (pd 1 (tube α β (pd 2 (pd 0 (H))))) 2 n := by rw [pderiv_comm 2 0 (H)];exact s1_02
  have s11_0 : Back α (pd 1 (pd 1 (tube α β (pd 0 (H))))) 2 n := merge2_1 (r:=2) (n:=n) s1_00 s1_20
  have s11_2 : Back α (pd 1 (pd 1 (tube α β (pd 2 (H))))) 0 n := back2_11 (r:=0) (n:=n) s111_ s11_0
  have s1_22 : Back α (pd 1 (tube α β (pd 2 (pd 2 (H))))) 0 n := back2_1 (r:=0) (n:=n) s11_2 s1_02
  have s_222 : Sharp α β (pd 2 (pd 2 (pd 2 (H)))) 0 n := back2_ (r:=0) (n:=n) s1_22 s_022
  have s12_ : Back α (pd 1 (pd 2 (tube α β (H)))) 1 (n+1) := front (r:=1) (n:=(n+1)) (partial_local 1 (partial_local 2 h)) (by omega)
  have s1_3 : Back α (pd 1 (tube α β (pd 3 (H)))) 1 (n+1) := back3_1 (r:=1) (n:=(n+1)) s12_ s1_0
  have s2_ : Back α (pd 2 (tube α β (H))) 3 (n+2) := front (r:=3) (n:=(n+2)) (partial_local 2 h) (by omega)
  have s_3 : Sharp α β (pd 3 (H)) 3 (n+2) := back3_ (r:=3) (n:=(n+2)) s2_ s_0
  have s_03 : Sharp α β (pd 0 (pd 3 (H))) 3 (n+1) := Sharp.down (n:=(n+1)) (r:=3) s_3 ((index_lo 3 ho).trans (by decide : 6 - (3:Coord).val ≤ 3)) (by omega)
  have s_23 : Sharp α β (pd 2 (pd 3 (H))) 1 (n+1) := back2_ (r:=1) (n:=(n+1)) s1_3 s_03
  exact ⟨s_222,s_23⟩

end Triple
end Pine71.Contact
end
end TripleEdge
end UnitSlateord9_23

section UnitSlateord9_21
-- TripleKill

set_option autoImplicit false

section TripleKill
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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

theorem three_extract (h : lineX α^m ∣ tube α β H) (hm : n+1 ≤ m) (hn : n+3≤14)
    (ho : Raw.index H ≤ 6) (hz : crest H=0) :
    lineX α ∣ tube α β (iter 0 (n+1) (pd 3 (pd 3 H))) := by
  obtain ⟨ha,hb⟩ := edge h hm hn ho
  have h₂ : Raw.index (pd 2 H) ≤ 4 := index_lo 2 ho
  have h₂₂ : Raw.index (pd 2 (pd 2 H)) ≤ 2 := index_lo 2 h₂
  have h₂₂₂ : Raw.index (pd 2 (pd 2 (pd 2 H))) ≤ 0 := index_lo 2 h₂₂
  have h₃ : Raw.index (pd 3 H) ≤ 3 := index_lo 3 ho
  have h₂₃ : Raw.index (pd 2 (pd 3 H)) ≤ 1 := index_lo 2 h₃
  have ea : lineX α ∣ tube α β (iter 0 n (pd 2 (pd 2 (pd 2 H)))) := by
    simpa only [Nat.sub_zero,iter_zero] using
      (at_top h₂₂₂ (show n≤14 by omega) (Nat.zero_le n)).mp (ha n le_rfl)
  have eb : lineX α ∣ tube α β (iter 0 n (pd 1 (pd 2 (pd 3 H)))) := by
    have he := (at_top h₂₃ (show n+1≤14 by omega) (show 1≤n+1 by omega)).mp (hb _ le_rfl)
    rw [Nat.add_sub_cancel] at he
    exact he
  rw [crest,neg_eq_zero] at hz
  have eq := congrArg (fun P : Form k => tube α β (iter 0 n P)) hz
  have hf (p : ℕ) (F : Form k) : iter 0 n ((p:Form k)*F) = (p:Form k)*iter 0 n F := by
    simpa only [map_natCast] using iter_factor 0 n (p : Polynomial k) F
  have hzero : iter 0 n (0:Form k)=0 := by
    simpa only [Nat.cast_zero,zero_mul] using hf 0 H
  rw [iter_plus,iter_plus,←Nat.cast_ofNat (n:=8),←Nat.cast_ofNat (n:=72),
    ←Nat.cast_ofNat (n:=108),hf,hf,hf,hzero,map_add,map_add,map_mul,map_mul,map_mul,
    map_natCast,map_natCast,map_natCast,map_zero] at eq
  rw [iter_next]
  apply strip_unit (small_unit (n:=108) (by decide) (by decide))
  rw [eq_neg_of_add_eq_zero_right eq]
  exact dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_right ea _) (dvd_mul_of_dvd_right eb _))

theorem triple_extract (h : lineX α^m ∣ tube α β H) (hm : n≤m) (hm₃ : 3≤m)
    (hn : n+2≤14) (ho : Raw.index H ≤ 6) (hz : crest H=0) :
    lineX α ∣ tube α β (iter 0 n (pd 3 (pd 3 H))) := by
  cases n with
  | zero =>
    rw [iter_zero]
    exact dvd_trans (dvd_pow_self _ (show m-1-1≠0 by omega)) (partial_drop (partial_drop h))
  | succ n => exact three_extract h hm hn ho hz

end Triple
end Pine71.Contact
end
end TripleKill

section TripleLift
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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

theorem degree_step (i : Coord) (h : F.totalDegree ≤ n) :
    (pd i F).totalDegree ≤ n-1 := by
  rw [←weightedTotalDegree_one] at h ⊢
  exact (weightedTotalDegree_pderiv_le_sub 1 i F).trans (Nat.sub_le_sub_right h 1)

theorem erase_positive (hr : Raw.index F ≤ 0) (hd : F.totalDegree ≤ 14)
    (hp : lineX α^m ∣ pd 0 F) :
    lineX α^m ∣ F - cc (F.coeff 0) := by
  apply line_coeff.mpr
  intro x
  rw [coeff_sub]
  by_cases hx : x=0
  · simp [hx]
  rw [coeff_C,if_neg (Ne.symm hx),sub_zero]
  by_cases he : x ∈ F.support
  · have hw : Contact.ord x ≤ 0 := le_trans (Finset.le_sup (f:=Finsupp.weight Fin.val) he) hr
    rw [Contact.ord_eq] at hw
    have h₀ : 0 < x 0 := by
      by_contra h
      apply hx
      ext i
      fin_cases i <;> simp <;> omega
    have hm := (le_degreeOf_of_mem_support 0 he).trans ((degreeOf_le_totalDegree F 0).trans hd)
    obtain ⟨y,rfl⟩ := lower_term h₀
    simp only [Finsupp.add_apply,Finsupp.single_eq_same] at hm
    have hu : IsUnit ((y 0:Polynomial k)+1) := by
      have hh : ((y 0+1:ℕ):k)≠0 :=
        (CharP.cast_eq_zero_iff k 2130706433 (y 0+1)).not.mpr
          (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
      simpa only [map_natCast,Nat.cast_add_one,map_add,map_one] using (isUnit_iff_ne_zero.mpr hh).map Polynomial.C
    have hdv := line_coeff.mp hp y
    rw [coeff_pderiv] at hdv
    obtain ⟨a,ha⟩ := hu.exists_right_inv
    have ht := dvd_mul_of_dvd_left hdv a
    rwa [mul_assoc,ha,mul_one] at ht
  rw [notMem_support_iff.mp he]
  exact dvd_zero _

theorem lift_dvd (hr : Raw.index F ≤ 0) (hd : F.totalDegree ≤ n) (hn : n≤14)
    (hp : ∀ j≤n,lineX α^m ∣ tube α β (iter 0 j F)) : lineX α^m ∣ F := by
  induction n generalizing F with
  | zero =>
    rw [totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hd)] at hp ⊢
    have hv := hp 0 (Nat.zero_le _)
    rw [iter_zero,algHom_C,algebraMap_eq] at hv
    exact hv
  | succ n ih =>
    have hp' (j : ℕ) (hj : j≤n) : lineX α^m ∣ tube α β (iter 0 j (pd 0 F)) := by
      rw [←iter_next]
      exact hp (j+1) (by omega)
    have hr' : Raw.index (pd 0 F) ≤ 0 := index_lo 0 hr
    have hd' : (pd 0 F).totalDegree ≤ n := degree_step 0 hd
    have ht := ih hr' hd' (by omega) hp'
    have hu := erase_positive hr (hd.trans hn) ht
    have hv := carries (tube α β) hu
    rw [map_sub,algHom_C,algebraMap_eq] at hv
    have hc := (dvd_sub_right (hp 0 (Nat.zero_le _))).mp hv
    exact (dvd_sub_left hc).mp hu

theorem crest_flat (h : lineX α^m ∣ tube α β H) (hm : n≤m) (hm₃ : 3≤m)
    (hn : n+2≤14) (ho : Raw.index H ≤ 6) (hz : crest H=0)
    (hd : (pd 3 (pd 3 H)).totalDegree ≤ n) :
    lineX α ∣ pd 3 (pd 3 H) := by
  have hr : Raw.index (pd 3 (pd 3 H)) ≤ 0 := index_lo 3 (index_lo 3 ho)
  rw [←pow_one (lineX α)]
  apply lift_dvd (β:=β) hr hd (by omega)
  intro j hj
  rw [pow_one]
  exact triple_extract h (hj.trans hm) hm₃ (by omega) ho hz

end Triple
end Pine71.Contact
end
end TripleLift
end UnitSlateord9_21

section UnitSlateord9_3
-- TripleTwice

set_option autoImplicit false

section TripleTwice
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv


def term (α β : k) (H : Form k) (n r : ℕ) :=
  (n.choose r : Form k) * tube α β (iter 0 (n-r) (iter 1 r H))

def pair (α β : k) (H : Form k) (n : ℕ) : ℕ → Form k
  | 0 => term α β H n 0
  | r+1 => term α β H n (r+1) + lineX α * term α β H n r

theorem term_base :
    term α β (pd 0 H) n 0 = term α β H (n+1) 0 := by
  simp only [term,Nat.sub_zero,iter_zero,Nat.choose_zero_right,iter_next 0 n H]

theorem term_step :
    term α β (pd 0 H) n (r+1) + term α β (pd 1 H) n r =
      term α β H (n+1) (r+1) := by
  rw [term,term,term,iter_pd 1 0,←iter_next 0,←iter_next 1 r H,
    Nat.choose_succ_succ,Nat.cast_add,Nat.succ_sub_succ_eq_sub]
  by_cases hl : r<n
  · rw [show n-(r+1)+1 = n-r by omega]
    ring
  rw [Nat.choose_eq_zero_of_lt (show n<r+1 by omega),Nat.cast_zero]
  ring

theorem pair_step :
    pair α β (pd 0 H) n (r+1) + pair α β (pd 1 H) n r =
      pair α β H (n+1) (r+1) := by
  cases r with
  | zero => rw [pair,pair,pair,←term_step,term_base];ring
  | succ r =>
    rw [pair,pair,pair,←term_step,←term_step]
    ring

theorem iter_null (n : ℕ) : iter 0 n (0:Form k)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iter_more,ih,map_zero]

theorem twice (n r : ℕ) (H : Form k) (ho : Raw.index H ≤ r) :
    ∃ B : Form k, lineX α^r * iter 0 n (tube α β H) =
      lineX α^n * (pair α β H n r + lineX α^2 * B) := by
  induction n generalizing r H with
  | zero =>
    cases r with
    | zero => exact ⟨0,by simp [pair,term]⟩
    | succ r =>
      cases r with
      | zero => exact ⟨0,by simp [pair,term]⟩
      | succ r =>
        refine ⟨lineX α^r * tube α β H,?_⟩
        simp [pair,term,Nat.choose_eq_zero_of_lt,pow_succ]
        ring
  | succ n ih =>
    have h0 : Raw.index (pd 0 H) ≤ r := index_lo 0 ho
    rw [iter_jet]
    cases r with
    | zero =>
      have h1 : pd 1 H = 0 := gone (show Raw.index H < (1:Coord).val by exact lt_of_le_of_lt ho (by decide))
      obtain ⟨B,hB⟩ := ih 0 _ h0
      refine ⟨B,?_⟩
      simp only [h1,map_zero,iter_null,pow_zero,one_mul,add_zero,pair,term_base] at hB ⊢
      rw [hB,pow_succ' (lineX α) n,mul_assoc]
    | succ r =>
      have h1 : Raw.index (pd 1 H) ≤ r := (index_lo 1 ho).trans (by simp)
      obtain ⟨B,hB⟩ := ih (r+1) _ h0
      obtain ⟨C',hC⟩ := ih r _ h1
      refine ⟨B+C',?_⟩
      rw [mul_add,show lineX α^(r+1)*(lineX α * iter 0 n (tube α β (pd 0 H))) =
        lineX α * (lineX α^(r+1)*iter 0 n (tube α β (pd 0 H))) by ring,
        hB,pow_succ' (lineX α) r,mul_assoc,hC,←pair_step,pow_succ' (lineX α) n]
      ring

end Triple
end Pine71.Contact
end
end TripleTwice

section TripleMatrix
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv


theorem iter_scalar (i : Coord) (j s : ℕ) [s.AtLeastTwo] (P : Form k) :
    iter i j (ofNat(s) * P) = ofNat(s) * iter i j P := by
  rw [←map_ofNat cc,iter_factor]
theorem iter_minus (i : Coord) (j : ℕ) (P : Form k) :
    iter i j (-P) = -iter i j P := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iter_more,ih,map_neg,iter_more]
theorem iter_power (i : Coord) (j s : ℕ) (P : Form k) :
    iter i j (lineX α^s * P) = lineX α^s * iter i j P := by
  rw [lineX,←map_pow,iter_factor]

theorem iter_mtwo (i : Coord) (j : ℕ) (P : Form k) :
    iter i j ((-2) * P) = (-2) * iter i j P := by
  simpa only [map_neg,map_ofNat] using iter_factor i j (-2:Polynomial k) P
theorem shift20 : pd 2 (pd 0 F) = pd 0 (pd 2 F) := pderiv_comm ..
theorem shift30 : pd 3 (pd 0 F) = pd 0 (pd 3 F) := pderiv_comm ..
theorem shift32 : pd 3 (pd 2 F) = pd 2 (pd 3 F) := pderiv_comm ..

theorem clean_row (h : lineX α^(n+2) ∣ F)
    (e : F = lineX α^n * (G + lineX α^2 * H)) : lineX α^2 ∣ G := by
  rw [e,pow_add,mul_dvd_mul_iff_left (pow_ne_zero _ (lineX_ne _))] at h
  exact (dvd_add_left (dvd_mul_right _ _)).mp h

theorem rowbase (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hM : n+0+2 ≤ 6+m) : lineX α^2 ∣
      1 * pair α β (H) n 6 := by
  have hd : lineX α^(n+0+2) ∣ lineX α^6 * iter 0 n (tube α β H) := by
    apply dvd_trans (pow_dvd_pow _ hM)
    rw [pow_add]
    exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ h)
  obtain ⟨b,e⟩ := twice (α:=α) (β:=β) n 6 (H) ho
  apply clean_row (H:=1 * b) hd
  linear_combination 1 * lineX α^0 * e

theorem row1 (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hM : n+1+2 ≤ 5+m) : lineX α^2 ∣
      1 * pair α β (pd 0 (H)) n 6 + (-2) * pair α β (pd 2 (H)) n 4 := by
  have hd : lineX α^(n+1+2) ∣ lineX α^5 * iter 0 n (pd 1 (tube α β H)) := by
    apply dvd_trans (pow_dvd_pow _ hM)
    rw [pow_add]
    exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ (partial_local 1 h))
  obtain ⟨b0,e0⟩ := twice (α:=α) (β:=β) n 6 (pd 0 (H)) ((index_lo 0 ho).trans (by decide : 6 - (0:Coord).val ≤ 6))
  obtain ⟨b2,e2⟩ := twice (α:=α) (β:=β) n 4 (pd 2 (H)) ((index_lo 2 ho).trans (by decide : 6 - (2:Coord).val ≤ 4))
  apply clean_row (H:=1 * b0 + (-2) * b2) hd
  simp only [jet1,jet2,jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,
    zero_mul,zero_add,add_zero,mul_zero,iter_mtwo,iter_power,iter_scalar,iter_plus,iter_minus,
    shift20,shift30,shift32,zero3 2 2 3 ho (by decide),map_zero,iter_null]
  rw [pow_add (lineX α) n 1]
  linear_combination 1 * lineX α^1 * e0 + (-2) * lineX α^1 * e2

theorem row2 (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hM : n+1+2 ≤ 4+m) : lineX α^2 ∣
      1 * pair α β (pd 0 (H)) n 6 + 6 * pair α β (pd 3 (H)) n 3 := by
  have hd : lineX α^(n+1+2) ∣ lineX α^4 * iter 0 n (pd 2 (tube α β H)) := by
    apply dvd_trans (pow_dvd_pow _ hM)
    rw [pow_add]
    exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ (partial_local 2 h))
  obtain ⟨b0,e0⟩ := twice (α:=α) (β:=β) n 6 (pd 0 (H)) ((index_lo 0 ho).trans (by decide : 6 - (0:Coord).val ≤ 6))
  obtain ⟨b3,e3⟩ := twice (α:=α) (β:=β) n 3 (pd 3 (H)) ((index_lo 3 ho).trans (by decide : 6 - (3:Coord).val ≤ 3))
  apply clean_row (H:=1 * b0 + 6 * b3) hd
  simp only [jet1,jet2,jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,
    zero_mul,zero_add,add_zero,mul_zero,iter_mtwo,iter_power,iter_scalar,iter_plus,iter_minus,
    shift20,shift30,shift32,zero3 2 2 3 ho (by decide),map_zero,iter_null]
  rw [pow_add (lineX α) n 1]
  linear_combination 1 * lineX α^1 * e0 + 6 * lineX α^1 * e3

theorem row111 (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hM : n+3+2 ≤ 3+m) : lineX α^2 ∣
      1 * pair α β (pd 0 (pd 0 (pd 0 (H)))) n 6 + (-6) * pair α β (pd 0 (pd 0 (pd 2 (H)))) n 4 + 12 * pair α β (pd 0 (pd 2 (pd 2 (H)))) n 2 + (-8) * pair α β (pd 2 (pd 2 (pd 2 (H)))) n 0 := by
  have hd : lineX α^(n+3+2) ∣ lineX α^3 * iter 0 n (pd 1 (pd 1 (pd 1 (tube α β H)))) := by
    apply dvd_trans (pow_dvd_pow _ hM)
    rw [pow_add]
    exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ (partial_local 1 (partial_local 1 (partial_local 1 h))))
  obtain ⟨b000,e000⟩ := twice (α:=α) (β:=β) n 6 (pd 0 (pd 0 (pd 0 (H)))) ((index_lo 0 ((index_lo 0 ((index_lo 0 ho).trans (by decide : 6 - (0:Coord).val ≤ 6))).trans (by decide : 6 - (0:Coord).val ≤ 6))).trans (by decide : 6 - (0:Coord).val ≤ 6))
  obtain ⟨b002,e002⟩ := twice (α:=α) (β:=β) n 4 (pd 0 (pd 0 (pd 2 (H)))) ((index_lo 0 ((index_lo 0 ((index_lo 2 ho).trans (by decide : 6 - (2:Coord).val ≤ 4))).trans (by decide : 4 - (0:Coord).val ≤ 4))).trans (by decide : 4 - (0:Coord).val ≤ 4))
  obtain ⟨b022,e022⟩ := twice (α:=α) (β:=β) n 2 (pd 0 (pd 2 (pd 2 (H)))) ((index_lo 0 ((index_lo 2 ((index_lo 2 ho).trans (by decide : 6 - (2:Coord).val ≤ 4))).trans (by decide : 4 - (2:Coord).val ≤ 2))).trans (by decide : 2 - (0:Coord).val ≤ 2))
  obtain ⟨b222,e222⟩ := twice (α:=α) (β:=β) n 0 (pd 2 (pd 2 (pd 2 (H)))) ((index_lo 2 ((index_lo 2 ((index_lo 2 ho).trans (by decide : 6 - (2:Coord).val ≤ 4))).trans (by decide : 4 - (2:Coord).val ≤ 2))).trans (by decide : 2 - (2:Coord).val ≤ 0))
  apply clean_row (H:=1 * b000 + (-6) * b002 + 12 * b022 + (-8) * b222) hd
  simp only [jet1,jet2,jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,
    zero_mul,zero_add,add_zero,mul_zero,iter_mtwo,iter_power,iter_scalar,iter_plus,iter_minus,
    shift20,shift30,shift32,zero3 2 2 3 ho (by decide),map_zero,iter_null]
  rw [pow_add (lineX α) n 3]
  linear_combination 1 * lineX α^3 * e000 + (-6) * lineX α^3 * e002 + 12 * lineX α^3 * e022 + (-8) * lineX α^3 * e222

theorem row12 (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hM : n+2+2 ≤ 3+m) : lineX α^2 ∣
      1 * pair α β (pd 0 (pd 0 (H))) n 6 + 6 * pair α β (pd 0 (pd 3 (H))) n 3 + (-2) * pair α β (pd 0 (pd 2 (H))) n 4 + (-12) * pair α β (pd 2 (pd 3 (H))) n 1 := by
  have hd : lineX α^(n+2+2) ∣ lineX α^3 * iter 0 n (pd 1 (pd 2 (tube α β H))) := by
    apply dvd_trans (pow_dvd_pow _ hM)
    rw [pow_add]
    exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ (partial_local 1 (partial_local 2 h)))
  obtain ⟨b00,e00⟩ := twice (α:=α) (β:=β) n 6 (pd 0 (pd 0 (H))) ((index_lo 0 ((index_lo 0 ho).trans (by decide : 6 - (0:Coord).val ≤ 6))).trans (by decide : 6 - (0:Coord).val ≤ 6))
  obtain ⟨b03,e03⟩ := twice (α:=α) (β:=β) n 3 (pd 0 (pd 3 (H))) ((index_lo 0 ((index_lo 3 ho).trans (by decide : 6 - (3:Coord).val ≤ 3))).trans (by decide : 3 - (0:Coord).val ≤ 3))
  obtain ⟨b02,e02⟩ := twice (α:=α) (β:=β) n 4 (pd 0 (pd 2 (H))) ((index_lo 0 ((index_lo 2 ho).trans (by decide : 6 - (2:Coord).val ≤ 4))).trans (by decide : 4 - (0:Coord).val ≤ 4))
  obtain ⟨b23,e23⟩ := twice (α:=α) (β:=β) n 1 (pd 2 (pd 3 (H))) ((index_lo 2 ((index_lo 3 ho).trans (by decide : 6 - (3:Coord).val ≤ 3))).trans (by decide : 3 - (2:Coord).val ≤ 1))
  apply clean_row (H:=1 * b00 + 6 * b03 + (-2) * b02 + (-12) * b23) hd
  simp only [jet1,jet2,jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,
    zero_mul,zero_add,add_zero,mul_zero,iter_mtwo,iter_power,iter_scalar,iter_plus,iter_minus,
    shift20,shift30,shift32,zero3 2 2 3 ho (by decide),map_zero,iter_null]
  rw [pow_add (lineX α) n 2]
  linear_combination 1 * lineX α^2 * e00 + 6 * lineX α^2 * e03 + (-2) * lineX α^2 * e02 + (-12) * lineX α^2 * e23

theorem row3 (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hM : n+1+2 ≤ 3+m) : lineX α^2 ∣
      1 * pair α β (pd 0 (H)) n 6 := by
  have hd : lineX α^(n+1+2) ∣ lineX α^3 * iter 0 n (pd 3 (tube α β H)) := by
    apply dvd_trans (pow_dvd_pow _ hM)
    rw [pow_add]
    exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ (partial_local 3 h))
  obtain ⟨b0,e0⟩ := twice (α:=α) (β:=β) n 6 (pd 0 (H)) ((index_lo 0 ho).trans (by decide : 6 - (0:Coord).val ≤ 6))
  apply clean_row (H:=1 * b0) hd
  simp only [jet1,jet2,jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,
    zero_mul,zero_add,add_zero,mul_zero,iter_mtwo,iter_power,iter_scalar,iter_plus,iter_minus,
    shift20,shift30,shift32,zero3 2 2 3 ho (by decide),map_zero,iter_null]
  rw [pow_add (lineX α) n 1]
  linear_combination 1 * lineX α^1 * e0

theorem row112 (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hM : n+3+2 ≤ 2+m) : lineX α^2 ∣
      1 * pair α β (pd 0 (pd 0 (pd 0 (H)))) n 6 + 6 * pair α β (pd 0 (pd 0 (pd 3 (H)))) n 3 + (-4) * pair α β (pd 0 (pd 0 (pd 2 (H)))) n 4 + (-24) * pair α β (pd 0 (pd 2 (pd 3 (H)))) n 1 + 4 * pair α β (pd 0 (pd 2 (pd 2 (H)))) n 2 := by
  have hd : lineX α^(n+3+2) ∣ lineX α^2 * iter 0 n (pd 1 (pd 1 (pd 2 (tube α β H)))) := by
    apply dvd_trans (pow_dvd_pow _ hM)
    rw [pow_add]
    exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ (partial_local 1 (partial_local 1 (partial_local 2 h))))
  obtain ⟨b000,e000⟩ := twice (α:=α) (β:=β) n 6 (pd 0 (pd 0 (pd 0 (H)))) ((index_lo 0 ((index_lo 0 ((index_lo 0 ho).trans (by decide : 6 - (0:Coord).val ≤ 6))).trans (by decide : 6 - (0:Coord).val ≤ 6))).trans (by decide : 6 - (0:Coord).val ≤ 6))
  obtain ⟨b003,e003⟩ := twice (α:=α) (β:=β) n 3 (pd 0 (pd 0 (pd 3 (H)))) ((index_lo 0 ((index_lo 0 ((index_lo 3 ho).trans (by decide : 6 - (3:Coord).val ≤ 3))).trans (by decide : 3 - (0:Coord).val ≤ 3))).trans (by decide : 3 - (0:Coord).val ≤ 3))
  obtain ⟨b002,e002⟩ := twice (α:=α) (β:=β) n 4 (pd 0 (pd 0 (pd 2 (H)))) ((index_lo 0 ((index_lo 0 ((index_lo 2 ho).trans (by decide : 6 - (2:Coord).val ≤ 4))).trans (by decide : 4 - (0:Coord).val ≤ 4))).trans (by decide : 4 - (0:Coord).val ≤ 4))
  obtain ⟨b023,e023⟩ := twice (α:=α) (β:=β) n 1 (pd 0 (pd 2 (pd 3 (H)))) ((index_lo 0 ((index_lo 2 ((index_lo 3 ho).trans (by decide : 6 - (3:Coord).val ≤ 3))).trans (by decide : 3 - (2:Coord).val ≤ 1))).trans (by decide : 1 - (0:Coord).val ≤ 1))
  obtain ⟨b022,e022⟩ := twice (α:=α) (β:=β) n 2 (pd 0 (pd 2 (pd 2 (H)))) ((index_lo 0 ((index_lo 2 ((index_lo 2 ho).trans (by decide : 6 - (2:Coord).val ≤ 4))).trans (by decide : 4 - (2:Coord).val ≤ 2))).trans (by decide : 2 - (0:Coord).val ≤ 2))
  apply clean_row (H:=1 * b000 + 6 * b003 + (-4) * b002 + (-24) * b023 + 4 * b022) hd
  simp only [jet1,jet2,jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,
    zero_mul,zero_add,add_zero,mul_zero,iter_mtwo,iter_power,iter_scalar,iter_plus,iter_minus,
    shift20,shift30,shift32,zero3 2 2 3 ho (by decide),map_zero,iter_null]
  rw [pow_add (lineX α) n 3]
  linear_combination 1 * lineX α^3 * e000 + 6 * lineX α^3 * e003 + (-4) * lineX α^3 * e002 + (-24) * lineX α^3 * e023 + 4 * lineX α^3 * e022

theorem row22 (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hM : n+2+2 ≤ 2+m) : lineX α^2 ∣
      1 * pair α β (pd 0 (pd 0 (H))) n 6 + 12 * pair α β (pd 0 (pd 3 (H))) n 3 + 36 * pair α β (pd 3 (pd 3 (H))) n 0 := by
  have hd : lineX α^(n+2+2) ∣ lineX α^2 * iter 0 n (pd 2 (pd 2 (tube α β H))) := by
    apply dvd_trans (pow_dvd_pow _ hM)
    rw [pow_add]
    exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ (partial_local 2 (partial_local 2 h)))
  obtain ⟨b00,e00⟩ := twice (α:=α) (β:=β) n 6 (pd 0 (pd 0 (H))) ((index_lo 0 ((index_lo 0 ho).trans (by decide : 6 - (0:Coord).val ≤ 6))).trans (by decide : 6 - (0:Coord).val ≤ 6))
  obtain ⟨b03,e03⟩ := twice (α:=α) (β:=β) n 3 (pd 0 (pd 3 (H))) ((index_lo 0 ((index_lo 3 ho).trans (by decide : 6 - (3:Coord).val ≤ 3))).trans (by decide : 3 - (0:Coord).val ≤ 3))
  obtain ⟨b33,e33⟩ := twice (α:=α) (β:=β) n 0 (pd 3 (pd 3 (H))) ((index_lo 3 ((index_lo 3 ho).trans (by decide : 6 - (3:Coord).val ≤ 3))).trans (by decide : 3 - (3:Coord).val ≤ 0))
  apply clean_row (H:=1 * b00 + 12 * b03 + 36 * b33) hd
  simp only [jet1,jet2,jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,
    zero_mul,zero_add,add_zero,mul_zero,iter_mtwo,iter_power,iter_scalar,iter_plus,iter_minus,
    shift20,shift30,shift32,zero3 2 2 3 ho (by decide),map_zero,iter_null]
  rw [pow_add (lineX α) n 2]
  linear_combination 1 * lineX α^2 * e00 + 12 * lineX α^2 * e03 + 36 * lineX α^2 * e33

theorem row13 (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hM : n+2+2 ≤ 2+m) : lineX α^2 ∣
      1 * pair α β (pd 0 (pd 0 (H))) n 6 + (-2) * pair α β (pd 0 (pd 2 (H))) n 4 := by
  have hd : lineX α^(n+2+2) ∣ lineX α^2 * iter 0 n (pd 1 (pd 3 (tube α β H))) := by
    apply dvd_trans (pow_dvd_pow _ hM)
    rw [pow_add]
    exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ (partial_local 1 (partial_local 3 h)))
  obtain ⟨b00,e00⟩ := twice (α:=α) (β:=β) n 6 (pd 0 (pd 0 (H))) ((index_lo 0 ((index_lo 0 ho).trans (by decide : 6 - (0:Coord).val ≤ 6))).trans (by decide : 6 - (0:Coord).val ≤ 6))
  obtain ⟨b02,e02⟩ := twice (α:=α) (β:=β) n 4 (pd 0 (pd 2 (H))) ((index_lo 0 ((index_lo 2 ho).trans (by decide : 6 - (2:Coord).val ≤ 4))).trans (by decide : 4 - (0:Coord).val ≤ 4))
  apply clean_row (H:=1 * b00 + (-2) * b02) hd
  simp only [jet1,jet2,jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,
    zero_mul,zero_add,add_zero,mul_zero,iter_mtwo,iter_power,iter_scalar,iter_plus,iter_minus,
    shift20,shift30,shift32,zero3 2 2 3 ho (by decide),map_zero,iter_null]
  rw [pow_add (lineX α) n 2]
  linear_combination 1 * lineX α^2 * e00 + (-2) * lineX α^2 * e02

theorem row23 (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hM : n+2+2 ≤ 1+m) : lineX α^2 ∣
      1 * pair α β (pd 0 (pd 0 (H))) n 6 + 6 * pair α β (pd 0 (pd 3 (H))) n 3 := by
  have hd : lineX α^(n+2+2) ∣ lineX α^1 * iter 0 n (pd 2 (pd 3 (tube α β H))) := by
    apply dvd_trans (pow_dvd_pow _ hM)
    rw [pow_add]
    exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ (partial_local 2 (partial_local 3 h)))
  obtain ⟨b00,e00⟩ := twice (α:=α) (β:=β) n 6 (pd 0 (pd 0 (H))) ((index_lo 0 ((index_lo 0 ho).trans (by decide : 6 - (0:Coord).val ≤ 6))).trans (by decide : 6 - (0:Coord).val ≤ 6))
  obtain ⟨b03,e03⟩ := twice (α:=α) (β:=β) n 3 (pd 0 (pd 3 (H))) ((index_lo 0 ((index_lo 3 ho).trans (by decide : 6 - (3:Coord).val ≤ 3))).trans (by decide : 3 - (0:Coord).val ≤ 3))
  apply clean_row (H:=1 * b00 + 6 * b03) hd
  simp only [jet1,jet2,jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,
    zero_mul,zero_add,add_zero,mul_zero,iter_mtwo,iter_power,iter_scalar,iter_plus,iter_minus,
    shift20,shift30,shift32,zero3 2 2 3 ho (by decide),map_zero,iter_null]
  rw [pow_add (lineX α) n 2]
  linear_combination 1 * lineX α^2 * e00 + 6 * lineX α^2 * e03


end Triple
end Pine71.Contact
end
end TripleMatrix
end UnitSlateord9_3

section UnitSlateord9_25
-- TripleToll

set_option autoImplicit false

section TripleToll
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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
theorem iter_one (i : Coord) (F : Form k) : iter i 1 F = pd i F := rfl

theorem twice8 (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hm : 9 ≤ m)  :
    lineX α^2 ∣ tube α β (iter 0 6 (pd 3 (pd 3 H))) := by
  obtain ⟨b,e⟩ := rowbase (n:=8) ho h (by omega)
  obtain ⟨b3,e3⟩ := row3 (n:=7) ho h (by omega)
  obtain ⟨b22,e22⟩ := row22 (n:=6) ho h (by omega)
  obtain ⟨b23,e23⟩ := row23 (n:=6) ho h (by omega)
  simp only [pair,term,Nat.reduceSub,iter_pd 1 0,←iter_next 0,Nat.reduceAdd,iter_zero,
    iter_one,show Nat.choose 6 0=1 by decide,
    show Nat.choose 6 2=15 by decide,
    show Nat.choose 6 3=20 by decide,
    show Nat.choose 6 5=6 by decide,
    show Nat.choose 6 6=1 by decide,
    show Nat.choose 7 5=21 by decide,
    show Nat.choose 7 6=7 by decide,
    show Nat.choose 8 5=56 by decide,
    show Nat.choose 8 6=28 by decide,Nat.choose_zero_right,Nat.cast_ofNat,Nat.cast_one] at e e3 e22 e23
  apply strip_unit (small_unit (n:=1008) (by decide) (by decide))
  rw [Nat.cast_ofNat]
  refine ⟨(-3) * b + 16 * b3 + 28 * b22 + (-56) * b23,?_⟩
  linear_combination (-3) * e + 16 * e3 + 28 * e22 + (-56) * e23

theorem twice9 (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hm : 9 ≤ m) (hz : crest H = 0) :
    lineX α^2 ∣ tube α β (iter 0 7 (pd 3 (pd 3 H))) := by
  obtain ⟨b,e⟩ := rowbase (n:=9) ho h (by omega)
  obtain ⟨b1,e1⟩ := row1 (n:=8) ho h (by omega)
  obtain ⟨b2,e2⟩ := row2 (n:=8) ho h (by omega)
  obtain ⟨b111,e111⟩ := row111 (n:=6) ho h (by omega)
  obtain ⟨b12,e12⟩ := row12 (n:=7) ho h (by omega)
  obtain ⟨b3,e3⟩ := row3 (n:=8) ho h (by omega)
  obtain ⟨b112,e112⟩ := row112 (n:=6) ho h (by omega)
  obtain ⟨b22,e22⟩ := row22 (n:=7) ho h (by omega)
  obtain ⟨b13,e13⟩ := row13 (n:=7) ho h (by omega)

  rw [crest,neg_eq_zero] at hz
  have ecrest := congrArg (fun P : Form k => tube α β (iter 0 6 P)) hz
  simp only [iter_plus,iter_scalar,iter_null,map_zero,map_add,map_mul,map_ofNat,←iter_next 0,
    Nat.reduceAdd] at ecrest
  simp only [pair,term,Nat.reduceSub,iter_pd 1 0,←iter_next 0,Nat.reduceAdd,iter_zero,
    iter_one,show Nat.choose 6 1=6 by decide,
    show Nat.choose 6 2=15 by decide,
    show Nat.choose 6 3=20 by decide,
    show Nat.choose 6 4=15 by decide,
    show Nat.choose 6 5=6 by decide,
    show Nat.choose 6 6=1 by decide,
    show Nat.choose 7 1=7 by decide,
    show Nat.choose 7 2=21 by decide,
    show Nat.choose 7 3=35 by decide,
    show Nat.choose 7 4=35 by decide,
    show Nat.choose 7 5=21 by decide,
    show Nat.choose 7 6=7 by decide,
    show Nat.choose 8 2=28 by decide,
    show Nat.choose 8 3=56 by decide,
    show Nat.choose 8 4=70 by decide,
    show Nat.choose 8 5=56 by decide,
    show Nat.choose 8 6=28 by decide,
    show Nat.choose 9 5=126 by decide,
    show Nat.choose 9 6=84 by decide,Nat.choose_zero_right,Nat.cast_ofNat,Nat.cast_one] at e e1 e2 e111 e12 e3 e112 e22 e13
  apply strip_unit (small_unit (n:=6480) (by decide) (by decide))
  rw [Nat.cast_ofNat]
  refine ⟨20 * b + (-90) * b1 + (-135) * b2 + 84 * b111 + 504 * b12 + 117 * b3 + (-252) * b112 + (-72) * b22 + (-216) * b13,?_⟩
  linear_combination 20 * e + (-90) * e1 + (-135) * e2 + 84 * e111 + 504 * e12 + 117 * e3 + (-252) * e112 + (-72) * e22 + (-216) * e13 + 84 * ecrest

end Triple
end Pine71.Contact
end
end TripleToll

section TripleDouble
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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

theorem twice_low (hr : Raw.index F ≤ 0)
    (h : lineX α^m ∣ tube α β F) (hm : n+2≤m) :
    lineX α^2 ∣ tube α β (iter 0 n F) := by
  obtain ⟨B,hB⟩ := twice (α:=α) (β:=β) n 0 F hr
  simp only [pow_zero,one_mul,pair,term,Nat.choose_zero_right,Nat.cast_one,
    Nat.sub_zero,iter_zero] at hB
  exact clean_row (dvd_trans (pow_dvd_pow _ hm) (iter_clean _ _ h)) hB

/-- Double vanishing at every point of order at least nine. -/
theorem crest_twice (h : lineX α^m ∣ tube α β H) (hm : 9 ≤ m)
    (ho : Raw.index H ≤ 6) (hz : crest H = 0)
    (hd : (pd 3 (pd 3 H)).totalDegree ≤ 7) :
    lineX α^2 ∣ pd 3 (pd 3 H) := by
  have hr : Raw.index (pd 3 (pd 3 H)) ≤ 0 := index_lo 3 (index_lo 3 ho)
  refine lift_dvd (β:=β) hr hd (by decide) ?_
  intro j hj
  by_cases hj₁ : j=7
  · rw [hj₁]
    exact twice9 ho h hm hz
  by_cases hj₂ : j=6
  · rw [hj₂]
    exact twice8 ho h hm
  exact twice_low hr (partial_drop (partial_drop h)) (by omega)

end Triple
end Pine71.Contact
end
end TripleDouble
end UnitSlateord9_25

section UnitSlateord9_16
-- TripleCap

set_option autoImplicit false

section TripleCap
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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
open Pine71.Bevel

theorem two_rows (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hj : j≤5) (hm : j+5 ≤ m) :
    lineX α^2 ∣ tube α β (iter 0 j (iter 1 6 H)) := by
  obtain ⟨B,hB⟩ := rowbase (n:=j+6) ho h (by omega)
  obtain ⟨G,hG⟩ := row3 (n:=j+5) ho h (by omega)
  interval_cases j
  · simp only [pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,iter_zero,
      show Nat.choose 6 6=1 by decide,show Nat.choose 6 5=6 by decide,
      show Nat.choose 5 6=0 by decide,show Nat.choose 5 5=1 by decide,
      Nat.cast_zero,Nat.cast_ofNat,Nat.cast_one,zero_mul,one_mul] at hB hG ⊢
    apply strip_unit (small_unit (n:=1) (by decide) (by decide))
    refine ⟨1*B - 6*G,?_⟩
    linear_combination 1 * hB - 6 * hG
  · simp only [pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,iter_zero,
      show Nat.choose 7 6=7 by decide,show Nat.choose 7 5=21 by decide,
      show Nat.choose 6 6=1 by decide,show Nat.choose 6 5=6 by decide,
      Nat.cast_zero,Nat.cast_ofNat,Nat.cast_one,zero_mul,one_mul] at hB hG
    apply strip_unit (small_unit (n:=7) (by decide) (by decide))
    refine ⟨2*B - 7*G,?_⟩
    linear_combination 2 * hB - 7 * hG
  · simp only [pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,iter_zero,
      show Nat.choose 8 6=28 by decide,show Nat.choose 8 5=56 by decide,
      show Nat.choose 7 6=7 by decide,show Nat.choose 7 5=21 by decide,
      Nat.cast_zero,Nat.cast_ofNat,Nat.cast_one,zero_mul,one_mul] at hB hG
    apply strip_unit (small_unit (n:=28) (by decide) (by decide))
    refine ⟨3*B - 8*G,?_⟩
    linear_combination 3 * hB - 8 * hG
  · simp only [pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,iter_zero,
      show Nat.choose 9 6=84 by decide,show Nat.choose 9 5=126 by decide,
      show Nat.choose 8 6=28 by decide,show Nat.choose 8 5=56 by decide,
      Nat.cast_zero,Nat.cast_ofNat,Nat.cast_one,zero_mul,one_mul] at hB hG
    apply strip_unit (small_unit (n:=84) (by decide) (by decide))
    refine ⟨4*B - 9*G,?_⟩
    linear_combination 4 * hB - 9 * hG
  · simp only [pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,iter_zero,
      show Nat.choose 10 6=210 by decide,show Nat.choose 10 5=252 by decide,
      show Nat.choose 9 6=84 by decide,show Nat.choose 9 5=126 by decide,
      Nat.cast_zero,Nat.cast_ofNat,Nat.cast_one,zero_mul,one_mul] at hB hG
    apply strip_unit (small_unit (n:=42) (by decide) (by decide))
    refine ⟨1*B - 2*G,?_⟩
    linear_combination 1 * hB - 2 * hG
  · simp only [pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,iter_zero,
      show Nat.choose 11 6=462 by decide,show Nat.choose 11 5=462 by decide,
      show Nat.choose 10 6=210 by decide,show Nat.choose 10 5=252 by decide,
      Nat.cast_zero,Nat.cast_ofNat,Nat.cast_one,zero_mul,one_mul] at hB hG
    apply strip_unit (small_unit (n:=462) (by decide) (by decide))
    refine ⟨6*B - 11*G,?_⟩
    linear_combination 6 * hB - 11 * hG

theorem six_shape (ho : Raw.index H ≤ 6) (hs : topSlope H ≤ n+12) :
    Raw.index (iter 1 6 H) ≤ 0 ∧ (iter 1 6 H).totalDegree ≤ n := by
  have hw (j : ℕ) :
      Raw.index (iter 1 j H) ≤ 6-j ∧ topSlope (iter 1 j H) ≤ n+12-2*j := by
    induction j with
    | zero => simpa only [iter_zero,mul_zero,Nat.sub_zero] using And.intro ho hs
    | succ j ih =>
      rw [iter_more]
      have he := (weightedTotalDegree_pderiv_le_sub slope 1 (iter 1 j H)).trans
        (Nat.sub_le_sub_right ih.2 _)
      rw [show slope 1=2 by decide] at he
      constructor
      · exact (index_lo 1 ih.1).trans (by simp; omega)
      · exact he.trans (by omega)
  exact ⟨(hw 6).1,(slope_range _).1.trans ((hw 6).2.trans (by omega))⟩

theorem six_coord (ho : Raw.index H ≤ 6) (hs : topSlope H ≤ n+12) (hn : n≤5)
    (h : lineX α^m ∣ tube α β H) (hm : n+5≤m) : lineX α^2 ∣ iter 1 6 H := by
  obtain ⟨hi,hd⟩ := six_shape ho hs
  exact lift_dvd (β:=β) hi hd (by omega)
    (fun j hj => two_rows ho h (by omega) (by omega))

end Triple
end Pine71.Contact
end
end TripleCap

section TripleGran
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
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
open Pine71.Bevel

theorem iter_coeff_div (i : Coord) (hh : y i + n < 2130706433)
    (h : localX α^m ∣ (iter i n H).coeff y) :
    localX α^m ∣ H.coeff (y + Finsupp.single i n) := by
  induction n generalizing H with
  | zero => simpa only [iter_zero,Finsupp.single_zero,add_zero] using h
  | succ n ih =>
    rw [iter_next] at h
    have he := ih (by omega) h
    rw [coeff_pderiv,Finsupp.add_apply,Finsupp.single_eq_same,add_assoc,
      ←Finsupp.single_add] at he
    have hu : IsUnit (((y i + n:ℕ):Polynomial k)+1) := by
      have hv : ((y i+n+1:ℕ):k)≠0 := (CharP.cast_eq_zero_iff k 2130706433 _).not.mpr
        (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
      simpa only [map_natCast,Nat.cast_add_one,map_add,map_one] using
        (isUnit_iff_ne_zero.mpr hv).map Polynomial.C
    obtain ⟨a,ha⟩ := hu.exists_right_inv
    have ht := dvd_mul_of_dvd_left he a
    rwa [mul_assoc,ha,mul_one] at ht

theorem six_coeff (ho : Raw.index H ≤ 6) (hs : topSlope H ≤ n+12) (hn : n≤5)
    (h : lineX α^m ∣ tube α β H) (hm : n+5≤m) (hx : x 1 = 6) :
    localX α^2 ∣ H.coeff x := by
  have he := six_coord ho hs hn h hm
  have hx' : Finsupp.single (1:Coord) 6 ≤ x := Finsupp.single_le_iff.mpr hx.ge
  let y := x - Finsupp.single 1 6
  have hy : y + Finsupp.single 1 6 = x := tsub_add_cancel_of_le hx'
  have h₆ : y 1 + 6 < 2130706433 := by
    have hv := congrArg (fun z : Shape => z 1) hy
    simp only [Finsupp.add_apply,Finsupp.single_eq_same] at hv
    omega
  exact hy ▸ iter_coeff_div 1 h₆ (line_coeff.mp he y)

end Triple
end Pine71.Contact
end
end TripleGran

section TripleFour
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv


variable {ι : Type} {pin msg : ι → k} {μ : ι → ℕ}
variable [Fintype ι] [CharP k 2130706433]
open Pine71.Bevel

theorem slope_four (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hb : H.totalDegree=b) (hu : Raw.index H=6) (hs : b+4 ≤ topSlope H)
    (hl : 8≤b) (hr : b≤13) (hm : b≤m+3) (d : ℕ) (hd : d≤262144) :
    262144 + d*(b-1) ≤ (∑ i,(m-μ i)) + altitude d H := by
  have hn : H ≠ 0 := by intro h;rw [h,totalDegree_zero] at hb;omega
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y => Finsupp.weight slope y)
  have ht : Finsupp.weight slope x = topSlope H := he.symm
  have ha : x.degree ≤ b := (le_totalDegree hx).trans hb.le
  have hw : ord x ≤ Raw.index H := Finset.le_sup (f:=fun x : Shape => ord x) hx
  have hz := ht
  rw [slope_eq,deg_eq] at hz
  have he' := deg_eq x
  rw [ord_eq] at hw
  by_cases hdeg : b-1 ≤ x.degree
  · exact (Nat.add_le_add_left (Nat.mul_le_mul_left d hdeg) _).trans
      (crest_bound hi hc hp hx ht (by omega : x 0 < m) _)
  have hx₁ : x 1 = 6 := by omega
  have ht' : topSlope H ≤ (b-8)+12 := by omega
  let v := fun i => if m ≤ μ i then 2 else if m-1 ≤ μ i then 1 else (0:ℕ)
  have hv : 2*262144 ≤ (∑ i,(m-μ i)) + ∑ i,v i := by
    have he : 2*262144 = ∑ _i : ι,(2:ℕ) := by simp [hc]
    rw [←sum_add_distrib,he]
    exact sum_le_sum (fun i _ => by unfold v;split_ifs <;> omega)
  have hh := roots_bound (J:=univ) (μ:=v) hi (mem_support_iff.mp hx) (fun i _ => by
    unfold v
    split
    · exact six_coeff hu.le ht' (by omega) (hp i).divides (by omega) hx₁
    split
    · rw [pow_one];exact peak_zero (hp i).divides hx ht (by omega)
    rw [pow_zero];exact one_dvd _)
  have hh' := Raw.ceiling d H x hx
  rw [show b-1=x.degree+1 by omega,mul_add,mul_one]
  omega

end Triple
end Pine71.Contact
end
end TripleFour
end UnitSlateord9_16
