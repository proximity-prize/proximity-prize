import ProximityPrize.SubmissionLower.Box7034
import ProximityPrize.SubmissionLower.Multiplicity7024

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

namespace Koala7034

noncomputable section
open MvPolynomial Finset
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000 jetPoint)
open K1 (K I)
open K1_14 (L liftPoly)
open scoped Classical BigOperators

open Koala7000.FloorBeforeFrob (hasseZ4 coeff_hasseZ4 hasseZ4_zero σB σB_jetPoint_fixed)
open Koala7000.Cascade26A (prime_not_dvd_hasse pow_dvd_of_forall_hasseZ4_dvd exactClass4)
open Koala7000.StaticDiff (pderivX support_pderivX_subset dX dX_eval dX_C dX_algebraMap dX_pow dX_zero)
open scoped Pointwise

open Koala7024.Contact (Factors factors_exist Leading leading_zero leading_mul)
open Koala7000.FloorBeforeFrob (hasseZ4_mul)

def pack (S : Finset Poly4) : Poly4 := ∏ p ∈ S, p

def mov (p : Poly4) : Prop := 1 ≤ (box p).a ∧ 1 ≤ (box p).r

def reserve (S : Finset Poly4) (Q : Poly4) (g : ℕ) : Finset Poly4 :=
  S.filter fun p => mov p ∧ p^(g+1) ∣ Q

lemma reserve_sub (S : Finset Poly4) (Q : Poly4) (g : ℕ) : reserve S Q g ⊆ S :=
  filter_subset _ _

def ZeroAt (v : Fin 4 → BaseField) (g : ℕ) (p : Poly4) : Prop :=
  ∀ i ≤ g, eval v (hasseZ4 i p) = 0

lemma strip {v : Fin 4 → BaseField} {p q : Poly4} {g : ℕ}
    (hn : eval v p ≠ 0) (h : ZeroAt v g (p*q)) : ZeroAt v g q := by
  let S := RingHom.ker (eval v)
  have hS : S.IsPrime := RingHom.ker_isPrime _
  have hp : p ∉ S := hn
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    by_contra he
    have hq : Leading hasseZ4 S q i :=
      ⟨fun j hj => ih j hj (hj.le.trans hi),he⟩
    have hz := leading_zero hasseZ4 hasseZ4_zero hp
    have hprod := leading_mul hasseZ4 hasseZ4_mul hS hz hq
    exact hprod.2 (h _ (by omega))

lemma pack_ne {P : Poly4} {A : Factors P} {S : Finset Poly4} (hs : S ⊆ A.s) :
    pack S ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (A.irr p (hs hp)).ne_zero

lemma pack_mem {p : Poly4} {S : Finset Poly4} (hp : p ∈ S) : p ∣ pack S :=
  dvd_prod_of_mem (fun q => q) hp

lemma pack_sub {S T : Finset Poly4} (ht : T ⊆ S) :
    pack S = pack (S \ T) * pack T := (Finset.prod_sdiff ht).symm

lemma pack_dvd {P : Poly4} {A : Factors P} {S : Finset Poly4} (hs : S ⊆ A.s) :
    pack S ∣ P := by
  simpa [pack] using A.prod_dvd hs (fun _ => 1) (G := P)
    (fun p hp => by simpa using A.dvd (hs hp))

lemma pack_mul_box {P : Poly4} {A : Factors P} {S T : Finset Poly4}
    (hs : S ⊆ A.s) (ht : T ⊆ S) :
    box (pack S) = box (pack (S \ T)) + box (pack T) := by
  rw [pack_sub ht,box_mul (pack_ne (Subset.trans sdiff_subset hs)) (pack_ne (Subset.trans ht hs))]

lemma pack_zero {P : Poly4} (A : Factors P) {v : Fin 4 → BaseField} (h : eval v P = 0) :
    eval v (pack A.s) = 0 := by
  have hz : eval v (∏ p ∈ A.s, p ^ A.m p) = 0 := by
    obtain ⟨r,hr⟩ := A.repr.symm.dvd
    rw [hr,map_mul,h,zero_mul]
  rw [map_prod] at hz
  obtain ⟨p,hp,h0⟩ := prod_eq_zero_iff.mp hz
  rw [map_pow] at h0
  have hp0 : eval v p = 0 := by by_contra hn; exact pow_ne_zero _ hn h0
  rw [pack,map_prod]
  exact prod_eq_zero hp hp0

lemma reserve_dvd {P : Poly4} {A : Factors P} {S : Finset Poly4}
    (hs : S ⊆ A.s) (Q : Poly4) (g : ℕ) :
    pack (reserve S Q g) ^ (g+1) ∣ Q := by
  rw [pack,← Finset.prod_pow]
  refine A.prod_dvd (Subset.trans (reserve_sub _ _ _) hs) (fun _ => g+1) ?_
  exact fun _ hp => (mem_filter.mp hp).2.2

lemma cut_power {P : Poly4} {A : Factors P} {S : Finset Poly4}
    (hs : S ⊆ A.s) (Q : Poly4) (g : ℕ) (hn : Q ≠ 0) :
    (g+1) • box (pack (reserve S Q g)) ≤ box Q := by
  rw [← box_pow (pack_ne (Subset.trans (reserve_sub _ _ _) hs))]
  exact box_dvd hn (reserve_dvd hs Q g)

lemma cut {P : Poly4} {A : Factors P} {S : Finset Poly4}
    (hs : S ⊆ A.s) (Q : Poly4) (g : ℕ) (hn : Q ≠ 0) {y : Box} (hy : box Q ≤ y) :
    ∃ q : Poly4, q ≠ 0 ∧ q ∣ Q ∧
      box q ≤ y - (g+1) • box (pack (reserve S Q g)) ∧
      ∀ v : Fin 4 → BaseField, ZeroAt v g Q → eval v (pack (reserve S Q g)) ≠ 0 → ZeroAt v g q := by
  obtain ⟨q,hq⟩ := reserve_dvd hs Q g
  have hmul := hn
  rw [hq] at hmul
  have h₁ := left_ne_zero_of_mul hmul
  have h₂ := right_ne_zero_of_mul hmul
  refine ⟨q,h₂,⟨_,hq.trans (mul_comm _ _)⟩,?_,?_⟩
  · rw [hq,box_mul h₁ h₂,box_pow (pack_ne (Subset.trans (reserve_sub _ _ _) hs))] at hy
    simp only [Box.le_iff,Box.add_eq,Box.sub_eq] at hy ⊢
    omega
  · intro v hv h
    rw [hq] at hv
    apply strip _ hv
    rw [map_pow];exact pow_ne_zero _ h

lemma outside_partner {S : Finset Poly4} {Q p q : Poly4} {g : ℕ}
    (hp : p ∈ S \ reserve S Q g) (hi : Irreducible p) (hm : mov p)
    (ha : (box p).a < p7000) (hq : q ∣ Q) :
    ∃ j ≤ g, ¬ p ∣ hasseZ4 j q := by
  by_contra! h
  obtain ⟨hpS,hpR⟩ := mem_sdiff.mp hp
  exact hpR (mem_filter.mpr ⟨hpS,hm,(pow_dvd_of_forall_hasseZ4_dvd hi hm.1 ha g q h).trans hq⟩)

end
end Koala7034
