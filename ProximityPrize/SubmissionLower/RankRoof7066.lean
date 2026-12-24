import ProximityPrize.SubmissionLower.BookRectRoofSingle7054

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Roof
noncomputable section
open Finset
open scoped Classical BigOperators
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000)
open Koala7014.Bezout4Cap
open Koala7000.StaticSurface
open Koala7000.StaticDiff
open Koala7024.Contact (Factors)
open Rect Rect.Ladder Rect.Ladder.LocalCount

variable {u del} {M : P1.ModelAt 35619 u del} {Γ Δ Λ : Finset K}
  {F : P1.FamilyAt 178798 M Γ} {P L : Cap4} {T : ℚ}
  {S p : Poly4} {A : Factors S} {r W : ℕ}

lemma area_width (h : Chamber4 P) (hw : P.2.2.2 ≤ W) :
    (J4 P:ℚ) ≤ (3*(W:ℚ)^2/2)*P.1 := by
  have hw' : P.2.2.2 ≤ 2*P.1 := by unfold Chamber4 at h;omega
  have hx := J_bound h hw' le_rfl le_rfl
  let d : ℚ := P.1
  let w : ℚ := P.2.2.2
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hh : 0 ≤ w := Nat.cast_nonneg _
  have he : w ≤ 2*d := by unfold w d;exact_mod_cast hw'
  have hb : w ≤ (W:ℚ) := by unfold w;exact_mod_cast hw
  have hy : volume d w ≤ 6*(W:ℚ)^2*d := by
    have hu := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh hb 2) hd
    unfold volume
    split
    · linarith only [hu,pow_nonneg hh 3]
    next hn =>
      have hl := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd (le_of_not_ge hn) 2) hd
      linarith only [hu,hl,pow_nonneg hd 3,pow_nonneg (sub_nonneg.mpr he) 3]
  change 4*(J4 P:ℚ) ≤ volume d w at hx
  change (J4 P:ℚ) ≤ (3*(W:ℚ)^2/2)*d
  linarith only [hx,hy]

def shortRate (T : ℚ) (W : ℕ) := (2710000+3*T)*(3*(W:ℚ)^2/2)
def eitherCost (L : Cap4) (T : ℚ) (W : ℕ) (P : Cap4) :=
  shortRate T W*P.1 + 542000*(M4 P L L:ℚ)

lemma either_nonneg (h : Room L) (hT : 0 ≤ T) (p : Poly4) :
    0 ≤ eitherCost L T W (exactCap4 p) :=
  add_nonneg (by unfold shortRate;positivity)
    (mul_nonneg (by norm_num) (term_nonneg h p))

lemma either_total (h : Room L) (hT : 0 ≤ T)
    (hn : S ≠ 0) (hc : HasCap4 S (L,0)) (A : Factors S) (r W : ℕ) :
    (∑ p ∈ above A.s A.m r, eitherCost L T W (exactCap4 p)) ≤
      (shortRate T W*L.1+542000*(J4 L:ℚ))/(r+1:ℚ) := by
  have hlin : Linear (fun P => (P.1:ℚ)) := by
    constructor
    · simp [zeroCap4]
    · intro x y;simp [addCap4]
    · intro n x;simp [scaleCap4]
  have hD : (∑ p ∈ A.s, (A.m p:ℚ)*(exactCap4 p).1) ≤ (L.1:ℚ) := by
    rw [hlin.total _ _ (fun p hp => (A.irr p hp).ne_zero)]
    exact Nat.cast_le.mpr (exact_le hn hc A.repr.dvd).1
  have he := mass_ceiling h hn hc A
  apply (le_div_iff₀ (by positivity)).mpr
  rw [sum_mul]
  calc
    _ ≤ ∑ p ∈ above A.s A.m r, (A.m p:ℚ)*eitherCost L T W (exactCap4 p) := by
      apply sum_le_sum
      intro p hp
      rw [mul_comm _ ((r:ℚ)+1)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show r+1 ≤ A.m p from (mem_filter.mp hp).2))
        (either_nonneg h hT p)
    _ ≤ ∑ p ∈ A.s, (A.m p:ℚ)*eitherCost L T W (exactCap4 p) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ =>
        mul_nonneg (by positivity) (either_nonneg h hT p)
    _ = shortRate T W*(∑ p ∈ A.s, (A.m p:ℚ)*(exactCap4 p).1) +
        542000*(∑ p ∈ A.s, (A.m p:ℚ)*M4 (exactCap4 p) L L) := by
      rw [mul_sum,mul_sum,←sum_add_distrib]
      apply sum_congr rfl
      intro p _
      unfold eitherCost
      ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hD (by unfold shortRate;positivity))
      (mul_le_mul_of_nonneg_left he (by norm_num))

def crossedAt (M : P1.ModelAt 35619 u del) {Γ : Finset K} (F : P1.FamilyAt 178798 M Γ)
    (Δ : Finset K) (L : Cap4) (W : ℕ) :=
  ∀ p : Poly4, Irreducible p → HasCap4 p (L,0) → W < (exactCap4 p).2.2.2 →
    ∃ q : Poly4, ¬ p ∣ q ∧ HasCap4 q (L,0) ∧ ∀ γ ∈ Δ, q ∈ origin M F γ

lemma either_group (h : Room L) (hm : RangeOK M) (ht : peak M ≤ T)
    (hn : S ≠ 0) (hc : HasCap4 S (L,0)) (hS : weighted M S)
    (A : Factors S) (r : ℕ) (hd : Δ ⊆ Γ) (hx : crossedAt M F Δ L W) :
    Loss Δ (fun γ => mild A r (origin M F γ))
      ((shortRate T W*L.1+542000*(J4 L:ℚ))/(r+1:ℚ) + extra L L T/(r+1:ℚ)^2) := by
  intro Λ hs ho
  let U := above A.s A.m r
  let meet := fun p : Poly4 => Λ.filter fun γ => p ∈ origin M F γ
  have he : Λ ⊆ U.biUnion meet := by
    intro γ hγ
    have hh := ho γ hγ
    unfold mild at hh
    push Not at hh
    obtain ⟨p,hp,h₁,h₂⟩ := hh
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨hp,h₂⟩,mem_filter.mpr ⟨hγ,h₁⟩⟩
  have hT : 0 ≤ T := le_trans (by unfold peak;dsimp;positivity) ht
  have hcard : (Λ.card:ℚ) ≤ ∑ p ∈ U, ((meet p).card:ℚ) := by
    exact_mod_cast (card_le_card he).trans card_biUnion_le
  refine hcard.trans (le_trans ?_ (add_le_add (either_total h hT hn hc A r W) (total_extra h.ok hT hn hc A r)))
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro p hp
  have hP := (mem_filter.mp hp).1
  have hI := A.irr p hP
  have hv := A.dvd hP
  have hb := divides_cap hn hc hv
  have hz := isZFree_of_hasCap4 hb
  have hj := chamber4_exactCap4 p
  have sub : meet p ⊆ Δ := (filter_subset _ _).trans hs
  by_cases hw : (exactCap4 p).2.2.2 ≤ W
  · have hu := surface hm ht (constant_le hm) hI ((exact_le hn hc hv).1.trans_lt
      (h.low.trans_lt (by decide))) hz (hS _ hI hv) (sub.trans hd)
      (fun γ hγ => (mem_filter.mp hγ).2)
    refine hu.trans (add_le_add ?_ le_rfl)
    unfold eitherCost shortRate
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (area_width hj hw) (by positivity)).trans
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) (term_nonneg h p)))
  obtain ⟨q,hq,hq',hqq⟩ := hx p hI hb (lt_of_not_ge hw)
  refine (h.pair (F:=F) hm hI hq (hasCap4_exactCap4 hz) hq' hb hj (sub.trans hd)
    (fun γ hγ => ⟨(mem_filter.mp hγ).2,hqq _ (sub hγ)⟩)).trans ?_
  unfold eitherCost shortRate
  exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (extra_nn hj hT hj))

end
end Koala7054.Roof
