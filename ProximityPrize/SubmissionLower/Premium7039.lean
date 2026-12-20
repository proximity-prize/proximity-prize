import ProximityPrize.SubmissionLower.SpinCost7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7039.Projection
open MvPolynomial Finset
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000 jetPoint)
open K1 (K)
open Koala7000.Cascade26A
open Koala7000.FloorBeforeFrob
open Koala7000.StaticDiff (IsZFree zCoeff isZFree_zCoeff)
open Koala7014.Bezout4Cap
open Koala7034
open scoped Classical BigOperators

noncomputable section


/-- When the common auxiliary polynomial has small slope degree, at most
one moving positive-slope component requires the more expensive estimate. -/
def needs (Q : Poly4) (n : ℕ) (f : Poly4) : Prop :=
  1 ≤ (box f).r ∧ f^n ∣ Q

lemma single_dvd {Q f g : Poly4} {n : ℕ} (hQ : Q ≠ 0) (hs : (box Q).r < 2*n)
    (hf : Irreducible f) (hg : Irreducible g)
    (hf' : needs Q n f) (hg' : needs Q n g) : f ∣ g := by
  by_contra hn
  obtain ⟨C,hC⟩ := hg'.2
  have hnd : ¬ f ∣ g^n := fun h => hn (hf.prime.dvd_of_dvd_pow h)
  have hv : (f*g)^n ∣ Q := by
    rw [mul_comm f g,mul_pow,hC]
    exact mul_dvd_mul_left _ (hf.prime.pow_dvd_of_dvd_mul_left _
      hnd (hC ▸ hf'.2))
  have ht := (box_dvd hQ hv).2.1
  rw [box_pow (mul_ne_zero hf.ne_zero hg.ne_zero),box_mul hf.ne_zero hg.ne_zero] at ht
  have h2 : 2 ≤ (box f).r + (box g).r := add_le_add hf'.1 hg'.1
  exact hs.not_ge (by rw [mul_comm];exact (Nat.mul_le_mul_left _ h2).trans ht)

theorem charge_once {Γ : Finset K} (V : K → Fin 4 → BaseField)
    (R : K → Prop) (c : Tariff) (e : ℕ)
    {Q P : Poly4} {n : ℕ} (hn : P ≠ 0) (hQ : Q ≠ 0) (hdeg : (box Q).r < 2*n)
    (hp : ∀ f : Poly4, Irreducible f → f ∣ P →
      ∀ S ⊆ Γ, (∀ γ ∈ S, eval (V γ) f = 0) → (∀ γ ∈ S, R γ) →
      10 * (S.card : ℤ) ≤ bill c (box f) + if needs Q n f then (e:ℤ) else 0)
    {Δ : Finset K} (hs : Δ ⊆ Γ) (hv : ∀ γ ∈ Δ, eval (V γ) P = 0) (hr : ∀ γ ∈ Δ, R γ) :
    10 * (Δ.card : ℤ) ≤ bill c (box P) + e := by
  by_cases h : ∃ f : Poly4, Irreducible f ∧ f ∣ P ∧ needs Q n f
  · obtain ⟨f,hf,⟨q,rfl⟩,hfee⟩ := h
    let S := Δ.filter fun γ => eval (V γ) f = 0
    let T := Δ.filter fun γ => ¬ eval (V γ) f = 0
    have hS : S ⊆ Δ := filter_subset _ _
    have hT : T ⊆ Δ := filter_subset _ _
    have hfs := hp f hf (dvd_mul_right _ _) S (Subset.trans hS hs)
      (fun _ h => (mem_filter.mp h).2) (fun γ h => hr γ (hS h))
    rw [if_pos hfee] at hfs
    have hq := right_ne_zero_of_mul hn
    have hqt : 10 * (T.card : ℤ) ≤ bill c (box q) := by
      refine bill_factors (Γ:=T) V R c hq ?_ (Subset.refl _) ?_ (fun γ h => hr γ (hT h))
      · intro g hg hd U hu hgu hur
        by_cases h0 : U = ∅
        · simp only [h0,card_empty,Nat.cast_zero,mul_zero,bill]; positivity
        have hf0 : ¬ needs Q n g := by
          intro hc
          obtain ⟨γ,hγ⟩ := Finset.nonempty_iff_ne_empty.mpr h0
          have hfg := single_dvd hQ hdeg hg hf hc hfee
          apply (mem_filter.mp (hu hγ)).2
          obtain ⟨x,rfl⟩ := hfg
          rw [map_mul,hgu γ hγ,zero_mul]
        simpa only [if_neg hf0, add_zero] using hp g hg (dvd_mul_of_dvd_right hd _)
          U (Subset.trans hu (Subset.trans hT hs)) hgu hur
      · intro γ hγ
        have ht := hv γ (hT hγ)
        rw [map_mul] at ht
        exact (mul_eq_zero.mp ht).resolve_left (mem_filter.mp hγ).2
    have hc : S.card + T.card = Δ.card := card_filter_add_card_filter_not _
    rw [box_mul hf.ne_zero hq,add_bill]
    omega
  · apply le_trans _ (le_add_of_nonneg_right (Int.natCast_nonneg _))
    refine bill_factors V R c hn ?_ hs hv hr
    intro f hf hd U hu hgu hur
    have hf0 : ¬needs Q n f := fun h' => h ⟨f,hf,hd,h'⟩
    simpa only [if_neg hf0,add_zero] using hp f hf hd U hu hgu hur


end
end Koala7039.Projection
