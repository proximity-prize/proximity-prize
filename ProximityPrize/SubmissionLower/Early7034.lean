import ProximityPrize.SubmissionLower.Exceptions7034
import ProximityPrize.SubmissionLower.Strip7034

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

/-- A single envelope can be used for every factor in an early cut. -/
structure Profile (x y : Box) (s t : ℕ) : Prop where
  xsmall : x ≤ ⟨118,26,1400000,477⟩
  ysmall : y ≤ ⟨216,48,1400000,842⟩
  rich : (1 ≤ y.r ∨ y.d = 0) ∧ 477 ≤ y.a ∧ 1 ≤ y.b
  window : t ≤ s ∧ s ≤ 300 ∧ t ≤ 66 ∧ 1 ≤ s
  limits : x.d + y.d ≤ s+2 ∧ x.r + y.r ≤ t+1

lemma Profile.mono {x x' y : Box} {s t : ℕ} (h : Profile x y s t) (hx : x' ≤ x) :
    Profile x' y s t := by
  refine ⟨hx.trans h.xsmall,h.ysmall,h.rich,h.window,?_,?_⟩
  · exact (Nat.add_le_add_right hx.1 _).trans h.limits.1
  · exact (Nat.add_le_add_right hx.2.1 _).trans h.limits.2

lemma Profile.sep {x y : Box} {s t : ℕ} (h : Profile x y s t) :
    y.d*x.a+x.d*y.a < p7000 :=
  lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul h.ysmall.1 h.xsmall.2.2.1)
    (Nat.mul_le_mul h.xsmall.1 h.ysmall.2.2.1)) (by decide)

theorem early_factor {u del} (M : P1.ModelAt 35115 u del) {Γ : Finset K}
    (F : P1.FamilyAt 179050 M Γ) (hlo : 3323 ≤ M.overhead) (hhi : M.overhead ≤ 3951)
    {S : Finset Poly4} {Q p q : Poly4} {g : ℕ}
    (hp : p ∈ S \ reserve S Q g) (hi : Irreducible p)
    (hq : q ∣ Q) (hn : q ≠ 0) {y : Box} (hy : box q ≤ y)
    {s t : ℕ} (h : Profile (box p) y s t)
    {Δ : Finset K} (hs : Δ ⊆ Γ)
    (hv : ∀ γ ∈ Δ, eval (labelJet M F γ) p = 0)
    (hw : ∀ γ ∈ Δ, ZeroAt (labelJet M F γ) g q) :
    10 * (Δ.card : ℤ) ≤ fee (box p) y s t := by
  have ha : (box p).a < p7000 := h.xsmall.2.2.1.trans_lt (by decide)
  have hd : (box p).d ≤ 118 := h.xsmall.1
  obtain ⟨htr,hac,hb⟩ := h.rich
  obtain ⟨htu,hsm,htm,hsp⟩ := h.window
  have main (B : Poly4) (hB : ¬ p ∣ B) (hc : box B ≤ y)
      (hvan : ∀ γ ∈ Δ, eval (labelJet M F γ) B = 0) :
      10 * (Δ.card : ℤ) ≤ fee (box p) y s t :=
    pair_count M F hlo hhi hi hB le_rfl hc (Box.rd p) htu hsm htm hsp
      h.limits.1 h.limits.2 ha h.sep hs hv hvan
  by_cases hm : mov p
  · obtain ⟨i,hi',hiB⟩ := outside_partner hp hi hm ha hq
    exact main _ hiB ((box_hasse i q).trans hy) (fun γ hγ => hw γ hγ i hi')
  by_cases hpq : p ∣ q
  case neg =>
    refine main q hpq hy ?_
    intro γ hγ
    simpa only [hasseZ4_zero] using hw γ hγ 0 (Nat.zero_le g)
  have hpy := (box_dvd hn hpq).trans hy
  have hf := fee_floor (box p) y s t (Box.rd p) htu hb
  have hnz : 0 ≤ zht (box p) := by unfold zht;positivity
  by_cases hd0 : (box p).d = 0
  · have hu := count_no_spatial M F hi.ne_zero hd0 ha hv
    omega
  by_cases hr : (box p).r = 0
  · have hnd := no_diff_div hi hr (by omega) (hd.trans_lt (by decide))
    have htr : 1 ≤ y.r := htr.resolve_right (by have := hpy.1;omega)
    exact main _ hnd ((differential_cap hr).trans ⟨hpy.1,htr,hpy.2.2⟩)
      (fun γ hγ => differential_vanish M F γ hr (hv γ hγ))
  have ha0 : (box p).a = 0 := by unfold mov at hm;omega
  by_cases hb0 : (box p).b = 0
  · have hu := count_static M F hlo hhi hi.ne_zero hd ha0 hb0 hs hv
    omega
  have hc := conjugate_cap p
  have hdv : ¬ p ∣ conjugate p := by
    intro hdiv
    have hb' : (box p).b ≤ (box p).a := ((box_dvd (conjugate_ne hi.ne_zero) hdiv).trans hc).2.2.2
    omega
  have hcy : box (conjugate p) ≤ y :=
    hc.trans ⟨hpy.1,hpy.2.1,h.xsmall.2.2.2.trans hac,by dsimp;omega⟩
  exact main _ hdv hcy (fun γ hγ => conjugate_vanish M F (hs hγ) ha0 (hv γ hγ))

lemma pack_sum {P : Poly4} {A : Factors P} {S : Finset Poly4} (hS : S ⊆ A.s)
    {v : K → Fin 4 → BaseField} {R : K → Prop} {Γ : Finset K}
    (y : Box) (s t : ℕ)
    (h : ∀ p ∈ S, ∀ T ⊆ Γ, (∀ γ ∈ T, eval (v γ) p = 0) → (∀ γ ∈ T, R γ) →
      10 * (T.card : ℤ) ≤ fee (box p) y s t)
    {Δ : Finset K} (hs : Δ ⊆ Γ) (hv : ∀ γ ∈ Δ, eval (v γ) (pack S) = 0)
    (hw : ∀ γ ∈ Δ, R γ) : 10 * (Δ.card : ℤ) ≤ fee (box (pack S)) y s t := by
  induction S using Finset.induction_on generalizing Δ with
  | empty =>
    have h0 : Δ = ∅ := eq_empty_iff_forall_notMem.mpr (fun γ hγ => by simpa [pack] using hv γ hγ)
    simp [h0,pack,box_one,fee,zht,mix]
  | insert p S hp ih =>
    have he : pack (insert p S) = p * pack S := Finset.prod_insert hp
    have hS' : S ⊆ A.s := Subset.trans (subset_insert _ _) hS
    let T := Δ.filter (fun γ => eval (v γ) p = 0)
    let U := Δ.filter (fun γ => ¬ eval (v γ) p = 0)
    have hT : T ⊆ Δ := filter_subset _ _
    have hU : U ⊆ Δ := filter_subset _ _
    have hp0 := h p (mem_insert_self _ _) T (Subset.trans hT hs) (fun _ hm => (mem_filter.mp hm).2)
      (fun γ hm => hw γ (hT hm))
    have hu0 := ih hS' (fun q hq => h q (mem_insert_of_mem hq)) (Subset.trans hU hs) (by
      intro γ hγ
      have hv0 := hv γ (hU hγ)
      rw [he,map_mul] at hv0
      exact (mul_eq_zero.mp hv0).resolve_left (mem_filter.mp hγ).2)
      (fun γ hm => hw γ (hU hm))
    have ht : T.card + U.card = Δ.card := card_filter_add_card_filter_not _
    rw [he,box_mul (A.irr p (hS (mem_insert_self _ _))).ne_zero (pack_ne hS'),fee_add]
    omega

lemma early_count {u del} (M : P1.ModelAt 35115 u del) {Γ : Finset K}
    (F : P1.FamilyAt 179050 M Γ) (hlo : 3323 ≤ M.overhead) (hhi : M.overhead ≤ 3951)
    {P : Poly4} {A : Factors P} {S : Finset Poly4} (hS : S ⊆ A.s)
    {Q : Poly4} {g : ℕ} (hQ : Q ≠ 0) {z : Box} (hz : box Q ≤ z)
    {s t : ℕ} {x : Box} (hx : box (pack (S \ reserve S Q g)) ≤ x) (hrd : x.r ≤ x.d)
    (h : Profile x (z - (g+1) • box (pack (reserve S Q g))) s t)
    {Δ : Finset K} (hs : Δ ⊆ Γ)
    (hv : ∀ γ ∈ Δ, eval (labelJet M F γ) (pack S) = 0)
    (hw : ∀ γ ∈ Δ, ZeroAt (labelJet M F γ) g Q)
    (ha : ∀ γ ∈ Δ, eval (labelJet M F γ) (pack (reserve S Q g)) ≠ 0) :
    10 * (Δ.card : ℤ) ≤ fee x (z - (g+1) • box (pack (reserve S Q g))) s t := by
  obtain ⟨q,hn,hq,hy,hk⟩ := cut hS Q g hQ hz
  have hT : S \ reserve S Q g ⊆ A.s := Subset.trans sdiff_subset hS
  let y := z - (g+1) • box (pack (reserve S Q g))
  let y' : Box := ⟨y.d,min y.d y.r,y.a,y.b⟩
  have hy' : y' ≤ y := ⟨le_rfl,min_le_right _ _,le_rfl,le_rfl⟩
  have hq' : box q ≤ y' := ⟨hy.1,le_min ((Box.rd q).trans hy.1) hy.2.1,hy.2.2⟩
  have hm : y'.r ≤ y'.d := min_le_left _ _
  have h' : Profile x y' s t := by
    change Profile x y s t at h
    refine ⟨h.xsmall,hy'.trans h.ysmall,⟨?_,h.rich.2⟩,h.window,h.limits.1,?_⟩
    · have := h.rich.1
      dsimp only [y']
      omega
    · exact (Nat.add_le_add_left hy'.2.1 _).trans h.limits.2
  have hmxy := (fee_mono_left hx hm h.window.1).trans (fee_mono_right hy' hrd h.window.1)
  refine le_trans (pack_sum (v := labelJet M F) (R := fun γ => ZeroAt (labelJet M F γ) g q)
    hT y' s t ?_ hs ?_ (fun γ hγ => hk _ (hw γ hγ) (ha γ hγ))) hmxy
  · intro p hp T ht h₁ h₂
    have hpx := (box_dvd (pack_ne hT) (pack_mem hp)).trans hx
    exact early_factor M F hlo hhi hp (A.irr _ (hT hp)) hq hn hq' (h'.mono hpx) ht h₁ h₂
  · intro γ hγ
    have hv0 := hv γ hγ
    rw [pack_sub (reserve_sub _ Q g),map_mul] at hv0
    exact (mul_eq_zero.mp hv0).resolve_right (ha γ hγ)

end
end Koala7034
