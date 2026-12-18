import ProximityPrize.SubmissionLower.AsymSource7021
import ProximityPrize.SubmissionLower.CascadePairI7021

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

/-!
# Pricing a terminal pair with a second pole of independent degree

For each moving factor choose one coefficient of the differentiated asymmetric
donor giving a proper cut. Its zero set is charged by the ordinary pair bound.
Off that zero set the same coefficient supplies a nonvanishing witness for
the type I bound. Each estimate is linear in the exact class of the factor.
-/

namespace Koala7000.Cascade26A

open Polynomial MvPolynomial Finset
open K1 (I K)
open K1_14_1 (PoleData MarkResidues)
open Koala7000.IsolatedJet22J (p7000 Poly4 jetPoint)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open Koala7014.Bezout4Cap (Class4 Cap4 Chamber4 HasCap4 leClass4 leClass4_refl)
open Koala7000.StaticDiff (T7000 b7000 zCoeff)
open Koala7000.FloorBeforeFrob (Poly3 Poly5 emb34 hasseZ5 specFrob)
open Koala7000.MiddleBanks (WindowCert qRow21)
open Koala7014.CascadePair (coord5 pairRatesNat pairRatesINat pairGuardsIBool cascade_pair_bound cascade_pair_bound_I)
open Koala7014.ReverseCheck
open scoped Polynomial BigOperators

noncomputable section

theorem charge_pair21 {u del} (M : P1.ModelAt 34785 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (hlo : 1058 ≤ M.overhead) (hhi : M.overhead ≤ 3600)
    (Dpole : PoleData M.overhead.toNat)
    (hres : ∀ γ ∈ Γ, MarkResidues Dpole (M.label γ) (F.scalar γ))
    (h22J : IsolatedJet22JSpec7014)
    (W : WindowCert) (hk : b7000 + M.overhead.toNat ≤ b7000 + W.hi)
    (hsrc : AsymSource21 M F (qRow21 W.hi))
    {x m y : Class4} (hx : Chamber4 x.1) (hm : Chamber4 m.1) (hy : Chamber4 y.1)
    (hl : leClass4 x m)
    {P1 P2 : Poly4} (hP1_irr : Irreducible P1) (hndvd : ¬ (P1 ∣ P2))
    (hu : 1 ≤ (exactClass4 P1).1.2.2.1) (ha : 1 ≤ P1.degreeOf 3) (hp : P1.degreeOf 3 < p7000)
    (hP1_cap : HasCap4 P1 x) (hP2_cap : HasCap4 P2 y)
    (hC0 : Chamber4 (donor20 W.h0)) (hC1 : Chamber4 (donor20 W.h1))
    {H0' H1' : Poly5} (hH0'_ne : H0' ≠ 0) (hH1'_ne : H1' ≠ 0)
    (hH0'_prim : ∀ p : Poly3, Irreducible p → ¬ ∀ j i, emb34 p ∣ zCoeff i (H0'.coeff j))
    (hH1'_prim : ∀ p : Poly3, Irreducible p → ¬ ∀ j i, emb34 p ∣ zCoeff i (H1'.coeff j))
    (hH0'_deg : H0'.natDegree ≤ W.h0.A) (hH0'_cap : ∀ j, HasCap4 (H0'.coeff j) ((donor20 W.h0), W.h0.A))
    (hH1'_deg : H1'.natDegree ≤ W.h1.A) (hH1'_cap : ∀ j, HasCap4 (H1'.coeff j) ((donor20 W.h1), W.h1.A))
    (hguards : guards21 W m y = true)
    {Γ_pair : Finset K} (hsub : Γ_pair ⊆ Γ)
    (hvan1 : ∀ γ ∈ Γ_pair, MvPolynomial.eval (jetPoint M F γ) P1 = 0)
    (hvan2 : ∀ γ ∈ Γ_pair, MvPolynomial.eval (jetPoint M F γ) P2 = 0)
    (hvanH0 : ∀ γ ∈ Γ_pair, ∀ r0 ≤ W.h0.g, ∀ r1 ≤ W.h0.g,
      MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r1 (hasseZ5 r0 H0'))) = 0)
    (hvanH1 : ∀ γ ∈ Γ_pair, ∀ r0 ≤ W.h1.g, ∀ r1 ≤ W.h1.g,
      MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r1 (hasseZ5 r0 H1'))) = 0) :
    (Γ_pair.card : ℚ) ≤ ∑ i : Fin 5, (rates21 W m y i : ℚ) * (coord5 x i : ℚ) := by
  classical
  let q := qRow21 W.hi
  obtain ⟨Q, j, hnd, hne, hdeg, hcap, hvan⟩ := asym_cut21 M F q hsrc hP1_irr hu ha hp
  have hch : Chamber4 (donor20 q) := by unfold q qRow21; split_ifs <;> unfold Chamber4 <;> decide
  have hg := hguards
  simp only [guards21, Bool.and_eq_true] at hg
  let bad (γ : K) := MvPolynomial.eval (jetPoint M F γ) (Q.coeff j) = 0
  let A := Γ_pair.filter bad
  let B := Γ_pair.filter (fun γ => ¬ bad γ)
  have hcard : A.card + B.card = Γ_pair.card :=
    Finset.card_filter_add_card_filter_not (s := Γ_pair) bad
  have hA : A ⊆ Γ_pair := Finset.filter_subset _ _
  have hB : B ⊆ Γ_pair := Finset.filter_subset _ _
  have ha' := cascade_pair_bound M F hlo hhi Dpole hres h22J hk
    (y := (donor20 q, 60000)) hx hch hm hch hl (leClass4_refl _)
    hP1_irr hnd hP1_cap (hcap j) hC0 hC1 hH0'_ne hH1'_ne hH0'_prim hH1'_prim
    hH0'_deg hH0'_cap hH1'_deg hH1'_cap hg.1 (hA.trans hsub)
    (fun γ hγ => hvan1 γ (hA hγ)) (fun _ hγ => (Finset.mem_filter.mp hγ).2)
    (fun γ hγ => hvanH0 γ (hA hγ)) (fun γ hγ => hvanH1 γ (hA hγ))
  have hb' := cascade_pair_bound_I M F hlo hhi Dpole hres h22J hk
    hx hy hm hy hl (leClass4_refl _)
    hP1_irr hndvd hP1_cap hP2_cap hC0 hch hH0'_ne hne hH0'_prim
    hH0'_deg hH0'_cap hdeg hcap hg.2 (hB.trans hsub)
    (fun _ hγ => ⟨j, (Finset.mem_filter.mp hγ).2⟩)
    (fun γ hγ => hvan1 γ (hB hγ)) (fun γ hγ => hvan2 γ (hB hγ))
    (fun γ hγ => hvanH0 γ (hB hγ)) (fun γ hγ => hvan γ (hsub (hB hγ)))
  rw [← hcard, Nat.cast_add]
  refine (add_le_add ha' hb').trans_eq ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [rates21, Nat.cast_add, add_mul, q]

theorem charge_comparison20 (W : WindowCert) (d : ℕ) (hd : 3 ≤ d) (hu : d ≤ 7)
    (hhi : isHiWindow W = true) (hg : guards20 W = true)
    :
    let E := (termParams W).2.1
    let H := (termParams W).2.2
    let J := if 6 ≤ d then H else E
    guard20 W d = true ∧ price20 W (cEnd20 W) d 1 ≤ J := by
  simp only [guards20, Bool.and_eq_true] at hg
  obtain ⟨⟨⟨⟨⟨h3, h4⟩, h5⟩, h6⟩, h7⟩, _⟩ := hg
  have he : (termParams W).2.1 = small20 W (cEnd20 W) 1 := by
    dsimp only [termParams]; rw [ite_eq_left hhi]; rfl
  have hh : (termParams W).2.2 = large20 W (cEnd20 W) 1 := by
    dsimp only [termParams]; rw [ite_eq_left hhi]; rfl
  dsimp only
  rw [he, hh]
  constructor
  · rcases (show d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 by omega) with rfl | rfl | rfl | rfl | rfl
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
  by_cases hc : 6 ≤ d
  · rw [ite_eq_left hc]
    have hle (v : ℕ) : price20 W (cEnd20 W) d v ≤ large20 W (cEnd20 W) v := by
      unfold large20; apply le_max_of_le_left; rcases (show d = 6 ∨ d = 7 by omega) with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    exact hle 1
  · rw [ite_eq_right hc]
    have hle (v : ℕ) : price20 W (cEnd20 W) d v ≤ small20 W (cEnd20 W) v := by
      unfold small20; apply le_max_of_le_left; rcases (show d = 3 ∨ d = 4 ∨ d = 5 by omega) with rfl | rfl | rfl
      · exact (le_max_left _ _).trans (le_max_left _ _)
      · exact (le_max_right _ _).trans (le_max_left _ _)
      · exact le_max_right _ _
    exact hle 1

theorem charge_narrow20 {u del} (M : P1.ModelAt 34785 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (hlo : 1058 ≤ M.overhead) (hhi : M.overhead ≤ 3600)
    (Dpole : PoleData M.overhead.toNat)
    (hres : ∀ γ ∈ Γ, MarkResidues Dpole (M.label γ) (F.scalar γ))
    (h22J : IsolatedJet22JSpec7014)
    (W : WindowCert) (d : ℕ) (hd : 3 ≤ d) (hk : b7000 + M.overhead.toNat ≤ b7000 + W.hi)
    (hsrc : AsymSource21 M F (qRow21 W.hi))
    {x : Class4} (hx : Chamber4 x.1) (hl : leClass4 x (max20 d)) (ha : 1 ≤ x.2)
    {P1 P2 : Poly4} (hP1_irr : Irreducible P1) (hndvd : ¬ (P1 ∣ P2)) (hP1z : x.2 = P1.degreeOf 3)
    (hu : 1 ≤ (exactClass4 P1).1.2.2.1)
    (hP1_cap : HasCap4 P1 x) (hP2_cap : HasCap4 P2 (tierPartnerCap (bank20 W d) (max20 d)))
    (hC0 : Chamber4 (donor20 W.h0)) (hC1 : Chamber4 (donor20 W.h1))
    {H0' H1' : Poly5} (hH0'_ne : H0' ≠ 0) (hH1'_ne : H1' ≠ 0)
    (hH0'_prim : ∀ p : Poly3, Irreducible p → ¬ ∀ j i, emb34 p ∣ zCoeff i (H0'.coeff j))
    (hH1'_prim : ∀ p : Poly3, Irreducible p → ¬ ∀ j i, emb34 p ∣ zCoeff i (H1'.coeff j))
    (hH0'_deg : H0'.natDegree ≤ W.h0.A) (hH0'_cap : ∀ j, HasCap4 (H0'.coeff j) ((donor20 W.h0), W.h0.A))
    (hH1'_deg : H1'.natDegree ≤ W.h1.A) (hH1'_cap : ∀ j, HasCap4 (H1'.coeff j) ((donor20 W.h1), W.h1.A))
    (hguards : guard20 W d = true)
    {E R : ℕ} (hE : price20 W (cEnd20 W) d 1 ≤ E)
    {Γ_pair : Finset K} (hsub : Γ_pair ⊆ Γ)
    (hvan1 : ∀ γ ∈ Γ_pair, MvPolynomial.eval (jetPoint M F γ) P1 = 0)
    (hvan2 : ∀ γ ∈ Γ_pair, MvPolynomial.eval (jetPoint M F γ) P2 = 0)
    (hvanH0 : ∀ γ ∈ Γ_pair, ∀ r0 ≤ W.h0.g, ∀ r1 ≤ W.h0.g,
      MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r1 (hasseZ5 r0 H0'))) = 0)
    (hvanH1 : ∀ γ ∈ Γ_pair, ∀ r0 ≤ W.h1.g, ∀ r1 ≤ W.h1.g,
      MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r1 (hasseZ5 r0 H1'))) = 0) :
    (Γ_pair.card : ℚ) + (tierHiExc W : ℚ) ≤
      (∑ i : Fin 5, (cEnd20 W i : ℚ) * (coord5 x i : ℚ)) + (E : ℚ) +
      ((x.2 : ℚ) - 1) * (R : ℚ) / 397 := by
  have hm : Chamber4 (max20 d).1 := by simp only [max20, Chamber4]; split_ifs <;> omega
  have hy : Chamber4 (tierPartnerCap (bank20 W d) (max20 d)).1 := by
    apply chamber4_tierPartnerCap _ _ hm
    · unfold bank20; split_ifs <;> decide
    · unfold bank20; split_ifs <;> simp only [max20] <;> split_ifs <;> omega
  have hp : P1.degreeOf 3 < p7000 := by
    rw [← hP1z]
    exact hl.2.trans_lt (by change 398 < p7000; decide)
  have hr := charge_pair21 M F hlo hhi Dpole hres h22J W hk hsrc hx hm hy hl
    hP1_irr hndvd hu (hP1z ▸ ha) hp hP1_cap hP2_cap hC0 hC1 hH0'_ne hH1'_ne
    hH0'_prim hH1'_prim hH0'_deg hH0'_cap hH1'_deg hH1'_cap hguards hsub hvan1 hvan2 hvanH0 hvanH1
  let c := cEnd20 W
  have hsum : ∑ i : Fin 5, rates20 W d 1 i * coord5 x i ≤
      (∑ i : Fin 5, c i * coord5 x i) + ∑ i : Fin 5, (rates20 W d 1 i - c i) * coord5 (max20 d) i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hx : coord5 x i ≤ coord5 (max20 d) i := by
      fin_cases i
      · exact hl.1.1
      · exact hl.1.2.1
      · exact hl.1.2.2.1
      · exact hl.1.2.2.2
      · exact hl.2
    calc
      _ ≤ (c i + (rates20 W d 1 i - c i)) * coord5 x i :=
        Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := by rw [Nat.add_mul]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hx) _
  have hfee := Nat.add_le_add_right hsum (tierHiExc W)
  rw [Nat.add_assoc] at hfee
  have hpaid : (∑ i : Fin 5, rates20 W d 1 i * coord5 x i) + tierHiExc W ≤
      (∑ i : Fin 5, c i * coord5 x i) + E :=
    hfee.trans (Nat.add_le_add_left hE _)
  refine (add_le_add_left hr _).trans (le_add_of_le_of_nonneg ?_ ?_)
  · change (∑ i : Fin 5, (rates20 W d 1 i : ℚ) * (coord5 x i : ℚ)) + (tierHiExc W : ℚ) ≤
      (∑ i : Fin 5, (c i : ℚ) * (coord5 x i : ℚ)) + (E : ℚ)
    exact_mod_cast hpaid
  · exact div_nonneg (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast ha))
      (Nat.cast_nonneg _)) (by norm_num)

end
end Koala7000.Cascade26A
