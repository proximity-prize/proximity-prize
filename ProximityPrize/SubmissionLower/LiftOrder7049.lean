import ProximityPrize.SubmissionLower.LiftConj7049

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

namespace Koala7049.Lift

open MvPolynomial Finset
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000 jetPoint)
open Koala7000.Bezout3Cap (DimLE4 pointKer4)
open Koala7014.Bezout4Cap
open Koala7044.Five
open Koala7044.Seed
open scoped Classical BigOperators ENat

noncomputable section

local instance ringLiftOrder7049 : CommRing Poly5 := inferInstance

open IsLocalRing

theorem small_cast4 (B:Ideal Poly4) [B.IsPrime] {n:ℕ}
    (hn:0 < n) (hlt:n < p7000): (n:Poly4) ∉ B:=by
  let ρ:= (Ideal.Quotient.mk B).comp (C:BaseField →+* Poly4)
  intro h
  have he:ρ (n:BaseField) = ρ 0:=by
    rw [map_zero,map_natCast]
    simpa only [map_natCast] using
      (show Ideal.Quotient.mk B (n:Poly4) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr h)
  exact (not_le_of_gt hlt) (Nat.le_of_dvd hn
    ((CharP.cast_eq_zero_iff BaseField p7000 n).mp (ρ.injective he)))

open Koala7000.Bezout3Cap (LengthAt4)

variable (D : Derivation BaseField Poly4 Poly4) {B : Ideal Poly4}

private lemma iter_add (n : ℕ) (x y : Poly4) :
    D^[n] (x + y) = D^[n] x + D^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,map_add,Function.iterate_succ_apply',
      Function.iterate_succ_apply']

private lemma iter_product (n : ℕ) {y : Poly4} (hy : ∀ k ≤ n, D^[k] y ∈ B) (x : Poly4) :
    D^[n] (x*y) ∈ B := by
  induction n generalizing x y with
  | zero => exact B.mul_mem_left _ (hy 0 le_rfl)
  | succ n ih =>
    rw [Function.iterate_succ_apply,D.leibniz,smul_eq_mul,smul_eq_mul,mul_comm y (D x),iter_add]
    exact B.add_mem (ih (fun k hk => hy (k+1) (Nat.succ_le_succ hk)) _)
      (ih (fun k hk => hy k (Nat.le_succ_of_le hk)) _)

/-- The transverse derivative detects a unit times the nth power at order n.
The entire argument uses ordinary derivatives only up to order r-1. -/
theorem length_iterate {r : ℕ} (hr : r ≤ p7000) (hb : B.IsPrime) {x p q : Poly4}
    (hx : x ∈ B) (hd : D x ∉ B)
    (hp : ∀ i < r, D^[i] p ∈ B) (hq : ∀ i < r, D^[i] q ∈ B) :
    (r : ℕ∞) ≤ LengthAt4 (Ideal.span {p,q}) B hb := by
  let I := Ideal.span {p,q}
  have hm (n : ℕ) (hn : n < r) (f : Poly4) (h : f ∈ I) : D^[n] f ∈ B := by
    obtain ⟨a,b,e⟩ := Ideal.mem_span_pair.mp h
    rw [←e,iter_add]
    exact B.add_mem (iter_product D n (fun k hk => hp k (hk.trans_lt hn)) a)
      (iter_product D n (fun k hk => hq k (hk.trans_lt hn)) b)
  let L:=Localization.AtPrime B
  let j:=algebraMap Poly4 L
  let J:=I.map j
  let m:=maximalIdeal L
  let «Y» :=Ideal.span {j x}
  have out (n:ℕ) (hn:n < p7000): ∀ s ∉ B,D^[n] (s * x ^ n) ∉ B:=by
    induction n with
    | zero =>
      intro s hs
      rw [pow_zero,mul_one]
      exact hs
    | succ n ih =>
      intro s hs h
      let t:=s * ((n+1:ℕ):Poly4) * D x + x * D s
      have ht:t ∉ B:=by
        intro htB
        have hh:s * ((n+1:ℕ):Poly4) * D x ∈ B:=
          (B.add_mem_iff_left (B.mul_mem_right (D s) hx)).mp htB
        have hh' := (hb.mem_or_mem hh).resolve_right hd
        exact small_cast4 B (Nat.succ_pos n) hn ((hb.mem_or_mem hh').resolve_left hs)
      apply ih (Nat.lt_of_succ_lt hn) t ht
      have eq:D (s * x ^ (n+1)) = t * x ^ n:=by
        rw [D.leibniz,D.leibniz_pow]
        simp only [smul_eq_mul,nsmul_eq_mul,Nat.add_sub_cancel,pow_succ x n,t]
        ring
      rw [Function.iterate_succ_apply,eq] at h
      exact h
  have hno (n:ℕ) (hn:n < r): ¬ «Y» ^ n ≤ J:=by
    intro h
    have hmem:j (x^n) ∈ I.map j:=by
      rw [map_pow]
      exact h (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self (j x)) n)
    obtain ⟨s,hs,hprod⟩:= (IsLocalization.algebraMap_mem_map_algebraMap_iff
      B.primeCompl L I (x^n)).mp hmem
    exact out n (hn.trans_le hr) s hs (hm n hn _ hprod)
  have hYm: «Y» ≤ m:= (Ideal.span_singleton_le_iff_mem _).mpr
    ((IsLocalization.AtPrime.to_map_mem_maximal_iff L B _).mpr hx)
  have step (n:ℕ) (hn:n < r):J ⊔ «Y» ^ (n+1) < J ⊔ «Y» ^ n:=by
    refine lt_of_le_of_ne (sup_le_sup le_rfl (Ideal.pow_le_pow_right (Nat.le_succ n))) ?_
    intro he
    apply hno n hn
    apply Submodule.le_of_le_smul_of_le_jacobson_bot (R:=L) (M:=L) (I:=m) (IsNoetherian.noetherian («Y» ^ n))
    · exact (IsLocalRing.jacobson_eq_maximalIdeal (R:=L) (⊥ : Ideal L) (show (⊥:Ideal L) ≠ ⊤ from bot_ne_top)).ge
    · change «Y» ^ n ≤ J ⊔ m • «Y» ^ n
      rw [smul_eq_mul]
      have h' : «Y» ^ n ≤ J ⊔ «Y» ^ (n+1):=by rw [he]; exact le_sup_right
      rw [pow_succ'] at h'
      exact h'.trans (sup_le_sup le_rfl (Ideal.mul_mono hYm le_rfl))
  have chain (n:ℕ) (hn:n ≤ r): (n:ℕ∞) ≤ Order.coheight (J ⊔ «Y» ^ n):=by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      exact (add_le_add_left (ih (Nat.le_of_succ_le hn)) 1).trans
        (Order.coheight_add_one_le (step n hn))
  have hc : (r : ℕ∞) ≤ Order.coheight J :=
    (chain r le_rfl).trans (Order.coheight_anti le_sup_left)
  exact hc.trans_eq (Module.length_quotient (R := L) (M := L) (N := J)).symm

end
end Koala7049.Lift
