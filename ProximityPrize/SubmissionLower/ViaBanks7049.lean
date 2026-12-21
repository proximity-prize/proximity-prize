import ProximityPrize.SubmissionLower.Adjust7049

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7049
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.MiddleBanks (WindowCert BankRow)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7000.Cascade26A
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open Koala7014.ReverseCheck
open Koala7024
open Koala7024.Contact
open scoped Classical BigOperators

noncomputable section

open Koala7014.CascadePair Koala7014.CascadePair.Surface Koala7039
open Koala7000.FloorBeforeFrob (IsResidualSurf)
variable {u del} {M : P1.ModelAt 35309 u del} {Γ : Finset K} {F : P1.FamilyAt T7000 M Γ}
  {A B C : Finset K} {W : WindowCert} {J : Marks} {f g : ℕ} {σ : Share}
  {prop : Poly4 → Prop} {b : Boundary} {xs : List Lot}

open Lift (roof Slab Regular)
open MvPolynomial
variable {d r i a k b₀ s lo hi : ℕ} {x : Class4} {p : Poly4}

open K1_14 (L)
open K1_14_1 (PoleData MarkResidues)
open Koala6971.Order2 (Source2 evalAt2 sourceHasse2)
open Koala7000.MiddleBanks (MiddleBanksData windowCheck)
open Koala7000.Bezout3Cap (sourceToPoly4 aeval_jetPoint_sourceToPoly4)
open Koala7000.StaticDiff (IsZFree zCoeff)
open Koala7000.StaticSurface (exactCap4 hasCap4_exactCap4 chamber4_exactCap4)
open Koala7000.FloorBeforeFrob (Poly5 hasseZ5 sourceToPoly5 sourceToPoly5_ne_zero
  sourceToPoly5_caps specFrob stripStaticContent5 cap4OfPoly5 chamber4_cap4OfPoly5
  hasseZ5_C_mul_of_isZFree sourceToPoly5_hasseZ sourceToPoly5_hasseV aeval_jetPoint_specFrob)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open Koala7000.Plucker (triWeightedAmbient_le_rect)

private lemma hasseDeriv_C_mul_poly5 (r : ℕ) (S : Poly4) (H : Poly5) :
    Polynomial.hasseDeriv r (Polynomial.C S * H) = Polynomial.C S * Polynomial.hasseDeriv r H := by
  rw [← Polynomial.smul_eq_C_mul, ← Polynomial.smul_eq_C_mul, map_smul]

private lemma specFrob_C_mul (S : Poly4) (H : Poly5) :
    specFrob (Polynomial.C S * H) = S * specFrob H := by
  rw [map_mul]; congr 1; simp [specFrob]

private lemma stripped_hasse_vanishing {u del} (M : P1.ModelAt 35309 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) {H : Source2} {S_stat : Poly4} {H' : Poly5} {g : ℕ}
    (hSZ : IsZFree S_stat) (hfac : sourceToPoly5 H = Polynomial.C S_stat * H')
    (hzero : ∀ γ ∈ Γ, ∀ r0 ≤ g, ∀ r1 ≤ g,
      evalAt2 (sourceHasse2 1 r1 (sourceHasse2 0 r0 H)) (M.label γ) (F.scalar γ) = 0) :
    ∀ γ ∈ Γ, MvPolynomial.eval (jetPoint M F γ) S_stat ≠ 0 →
      ∀ r0 ≤ g, ∀ r1 ≤ g,
        MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r1 (hasseZ5 r0 H'))) = 0 := by
  intro γ hγ hS_nz r0 hr0 r1 hr1
  have hprod0 : MvPolynomial.eval (jetPoint M F γ) S_stat *
      MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r1 (hasseZ5 r0 H'))) = 0 := by
    rw [← map_mul, ← specFrob_C_mul, ← hasseDeriv_C_mul_poly5, ← hasseZ5_C_mul_of_isZFree r0 hSZ,
      ← hfac, ← sourceToPoly5_hasseZ, ← sourceToPoly5_hasseV]
    change MvPolynomial.aeval (jetPoint M F γ)
      (specFrob (sourceToPoly5 (sourceHasse2 1 r1 (sourceHasse2 0 r0 H)))) = 0
    rw [aeval_jetPoint_specFrob, hzero γ hγ r0 hr0 r1 hr1, map_zero]
  exact (mul_eq_zero.mp hprod0).resolve_left hS_nz

private lemma separate {a b c : Cap4} (h : leCap4 (addCap4 a b) c) :
    leCap4 a c ∧ leCap4 b c := by
  unfold leCap4 addCap4 at *
  dsimp only at *
  omega
open Appendix
theorem static_origin {P : Poly4} {H : Poly5}
    (banks : MiddleBanksData M F W) (ok : Admissible W)
    (hlo : 391 ≤ M.overhead) (hhi : M.overhead ≤ 3516)
    (hfac : sourceToPoly5 banks.H0 = Polynomial.C P * H) :
    Origin Γ (kernels M F) (b7000 + W.hi) (smallCost (b7000 + W.hi) (rowClass4 W.h0)) P := by
  have hn : ∃ j, (sourceToPoly5 banks.H0).coeff j ≠ 0 := by
    by_contra! he
    exact sourceToPoly5_ne_zero banks.H0_ne (Polynomial.ext fun j => by rw [he,Polynomial.coeff_zero])
  obtain ⟨j,hj⟩ := hn
  have hc := (sourceToPoly5_caps (triWeightedAmbient_le_rect _ _ _ _ _ _ _ _ banks.H0_amb)).2 j
  have wt : W.h0.S * T7000 + 2 * M.overhead.toNat * (W.h0.D + W.h0.w) < p7000 :=
    lt_of_le_of_lt (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ banks.hhi)) _) ok.2.2.2.1
  have ha : W.h0.A < p7000 := lt_of_le_of_lt ok.2.2.1 (by decide)
  have ho := price_origin M F hlo (by omega) banks.hhi banks.Dpole banks.hres
    banks.H0_amb wt (j:=j) (G:=(sourceToPoly5 banks.H0).coeff j) rfl hj
    (x:=rowClass4 W.h0) hc ok.2.1 ha
  apply ho.reduce (Finset.Subset.refl _)
  rw [hfac,Polynomial.coeff_C_mul]
  exact dvd_mul_right _ _

theorem via_banks
    (banks : MiddleBanksData M F W) (ok : Admissible W)
    (hlo : 391 ≤ M.overhead) (hhi : M.overhead ≤ 3516)
    (jet : IsolatedJet22JSpec7014) (cover : Books) (ef : Early) (lt₀ : Later) (tab : Panel W) :
    Γ.card ≤ 271328000000000000 := by
  have hk2 : 2 ≤ b7000 + M.overhead.toNat := by unfold b7000; omega
  obtain ⟨P,H,hp,hz,hN,hfac,hprime,hcap,hdeg,hrow,_⟩ :=
    stripStaticContent5 hk2 banks.H0_ne banks.H0_amb
  let A := Γ \ locus Γ (kernels M F) P
  have hA : A ⊆ Γ := Finset.sdiff_subset
  have hvan := stripped_hasse_vanishing M F hz hfac banks.H0_zero
  have hz3 : P.degreeOf 3 = 0 := by
    rw [degreeOf_eq_sup]
    exact Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => (hz m hm).le)
  have hd : leCap4 (exactClass4 P).1 (rowClass4 W.h0).1 := (separate hcap).1
  have src := make_supply banks ok hlo hhi jet hA hN hprime hdeg hrow (fun γ hγ =>
    hvan γ (hA hγ) (fun hh => (Finset.mem_sdiff.mp hγ).2
      (Finset.mem_filter.mpr ⟨hA hγ,RingHom.mem_ker.mpr hh⟩))) hcap
  obtain ⟨src1,base⟩ := ordinary_rows banks ok hlo hhi hA
  have hn := fun i => (src1 i).ne
  have hc := fun i => (src1 i).cap
  have census := obtain_census cover M F hlo hhi W banks.hhi ok.1
    banks.P1 banks.P1_ne banks.P1_amb hA hn hc
  have answers := obtain_answers M F hlo hhi W banks.hhi ok.1
    banks.P1 banks.P1_ne banks.P1_amb hA hn hc
  have ranges := obtain_ranges ef M F hlo hhi W banks.hhi ok.1
    banks.P1 banks.P1_ne banks.P1_amb hA hn hc census
  exact conclude hlo hhi banks.hlo banks.hhi hp hz3 hd (static_origin banks ok hlo hhi hfac)
    (A:=A) rfl src src1 base census answers ef lt₀ ranges ok.2.2.2.2.2.2 tab

end
end Koala7049
