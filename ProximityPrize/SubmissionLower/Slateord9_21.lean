import ProximityPrize.SubmissionLower.Slateord9_23
import ProximityPrize.SubmissionLower.Slateord9_17
set_option Elab.async false
set_option linter.all false
-- TripleKill
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section TripleKill
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency true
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
end Aster71.Contact
end
end TripleKill

section TripleLift
set_option autoImplicit false
set_option maxHeartbeats 400000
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
end Aster71.Contact
end
end TripleLift
