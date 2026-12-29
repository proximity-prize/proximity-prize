import ProximityPrize.SubmissionLower.Slateord5_16
set_option Elab.async false
set_option linter.all false
-- TripleChain
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section TripleChain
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
end Aster71.Contact
end
end TripleChain

section TripleCrest
set_option autoImplicit false
set_option maxHeartbeats 1200000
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
end Aster71.Contact
end
end TripleCrest
