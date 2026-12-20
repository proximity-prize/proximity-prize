import ProximityPrize.SubmissionLower.QuotientOracle7024
import ProximityPrize.SubmissionLower.Supply7039
import ProximityPrize.SubmissionLower.Remainder7039

/-! Lift the rectangular interpolants and apply the partition on the
complement of the static part of the common isolator. -/

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 56000
set_option backward.isDefEq.respectTransparency false

namespace Koala7000.Cascade26A

open Polynomial MvPolynomial Finset
open K1 (I K)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData CRTLift MarkResidues)
open Koala6971.Order2 (Source2 evalAt2 sourceHasse2 coeffAt2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4 jetPoint)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open Koala7014.Bezout4Cap (Cap4 Class4 Chamber4 addCap4 scaleCap4 addClass4 scaleClass4
  leCap4 leClass4 leCap4_refl leCap4_trans leClass4_refl leClass4_trans
  J4 M4 M4Z cap4Z I4 J4_nonneg M4_diag M4_symm23 M4_mono_right M4Z_axis_nonneg
  cap4OfRow chamber4_cap4OfRow Support4Cap HasCap4 hasCap4_mono hasCap4_add
  hasCap4_of_sourceToPoly4_tight)
open Koala7000.Bezout3Cap (sourceToPoly4 aeval_jetPoint_sourceToPoly4)
open Koala7000.StaticDiff (T7000 n7000 b7000 Cstat csConst cpConst
  IsZFree isZFree_of_hasCap4 staticJetPoint eval_staticJetPoint_eq_jetPoint
  dX dX_C dX_eval D2 static_lower_count moving_value_count vertical_prime_count zCoeff)
open Koala7000.StaticSurface (embedL4 TrueWeightLT exactCap4 chamber4_exactCap4
  hasCap4_exactCap4 leCap4_exactCap4_of_hasCap4 exactCap4_mul zvCoeff4
  trueWeightLT_of_dvd_zvCoeff4 static_surface_irred_count static_surface_product_count)
open Koala7000.FloorBeforeFrob (Poly3 Poly5 emb34 hasseZ4 hasseZ4_zero hasseZ4_mul
  hasseZ5 sourceToPoly5 sourceToPoly5_hasseZ specFrob zCoeff_coeff_sourceToPoly5 hasCap4_hasseZ4)
open Koala7000.MiddleBanks (BankRow WindowCert)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7014.CascadePair (eAxis coord5 Cstat_mono_mid cpConst_mono_mid)
open Koala7014.ReverseCheck
open Koala7024 Koala7039 Koala7014.CascadePair
open Koala7024.Contact
open scoped Polynomial BigOperators Pointwise

noncomputable section

open Koala7014.CascadePair (lastCut_of_symmetric)

def wt2 (h : ℕ) (r : BankRow) := r.S * T7000 + 2 * h * (r.D + r.w)

def sizeOK (W : WindowCert) : Prop :=
  wt2 W.hi W.h0 ≤ p7000 ∧
  (W.ones 4).S * T7000 + W.hi * ((W.ones 4).D + (W.ones 4).w) < p7000

instance (W : WindowCert) : Decidable (sizeOK W) := by unfold sizeOK; infer_instance

lemma wt2_mono (r : BankRow) {h H : ℕ} (hle : h ≤ H) : wt2 h r ≤ wt2 H r :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hle)) _


def ready (W : WindowCert) (s : Stage) : Prop :=
  Koala7000.MiddleBanks.skewCheck W.lo W.hi 25000 s.m s.r = true ∧ wt2 W.hi s.r < p7000

def classicFeasible (W : WindowCert) (e : Reserve) (k : ℕ) : Prop :=
  ∃ ss, (∀ s ∈ ss, ready W s) ∧ listOK W e W.skI.A ss ∧ checks (xPlan W) e ∧
    payTotal W e ss + k ≤ middleCap7040

def decoupledFeasible (W : WindowCert) (e : Reserve) (k : ℕ) : Prop :=
  ∃ ss ep0 tree, (∀ s ∈ ss, ready W s) ∧ listOK W e W.skI.A ss ∧
    decoupledChecks W e ss k ep0 tree

def feasible (W : WindowCert) (e : Reserve) (k : ℕ) : Prop :=
  classicFeasible W e k ∨ decoupledFeasible W e k

lemma feasible_of_classic {W : WindowCert} {e : Reserve} {k : ℕ} (ss : List Stage)
    (h1 : ∀ s ∈ ss, ready W s) (h2 : listOK W e W.skI.A ss) (h3 : checks (xPlan W) e)
    (h4 : payTotal W e ss + k ≤ middleCap7040) : feasible W e k :=
  Or.inl ⟨ss, h1, h2, h3, h4⟩

lemma feasible_of_decoupled {W : WindowCert} {e : Reserve} {k : ℕ}
    (ss : List Stage) (ep0 : BoxLeaf) (tree : BoxTree)
    (h1 : ∀ s ∈ ss, ready W s) (h2 : listOK W e W.skI.A ss)
    (h3 : decoupledChecks W e ss k ep0 tree) : feasible W e k :=
  Or.inr ⟨ss, ep0, tree, h1, h2, h3⟩

structure Carrier {u del} (M : P1.ModelAt 35115 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (W : WindowCert) (A : Finset K)
    (D : Donors (xPlan W) A (kernels M F)) : Prop where
  init : StartData D
  menu : Menu D M.overhead.toNat
  dataP : Package M F A W []
  offer : ∀ s, ready W s → Detected M F A W s

theorem Carrier.paid {u del} {M : P1.ModelAt 35115 u del} {Γ : Finset K}
    {F : P1.FamilyAt T7000 M Γ} {W : WindowCert} {A : Finset K}
    {D : Donors (xPlan W) A (kernels M F)} (b : Carrier M F W A D)
    {e : Reserve} {k : ℕ} (h : feasible W e k) :
    Payable M F A W e k := by
  rcases h with ⟨ss, h1, h2, h3, h4⟩ | ⟨ss, ep0, tree, h1, h2, h3⟩
  · exact Or.inl ⟨ss, ⟨b.dataP.1, fun s hs => b.offer s (h1 s hs), b.dataP.2.2⟩, h2, h3, h4⟩
  · exact Or.inr ⟨ss, ep0, tree, ⟨b.dataP.1, fun s hs => b.offer s (h1 s hs), b.dataP.2.2⟩, h2, h3⟩

structure Budget39 (W : WindowCert) : Prop where
  sizes : sizeOK W
  copy : W.ones 4 = W.ones 5
  init : common (xPlan W)
  hA : W.h0.A ≤ 25000
  plain : feasible W .plain 50000000000
  hard : ∀ {u del} (M : P1.ModelAt 35115 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (A : Finset K) (D : Donors (xPlan W) A (kernels M F)),
    391 ≤ M.overhead → M.overhead ≤ 3322 → W.lo ≤ M.overhead.toNat → M.overhead.toNat ≤ W.hi →
    A ⊆ Γ → Carrier M F W A D →
    ∀ p, Irreducible p → Terminal D p →
      ¬ordinaryCert (xPlan W) A (kernels M F) p → exceptional (exactClass4 p) →
      Settled M F A W p

theorem cascade_reverse_bound (cov : Koala7000.Anchor25QCert.Coverage) {u del} (M : P1.ModelAt 35115 u del) {Γ : Finset K}
    (F : P1.FamilyAt T7000 M Γ) (hlo : 391 ≤ M.overhead) (hmid : M.overhead ≤ 3322)
    (h22J : IsolatedJet22JSpec7014)
    (W : WindowCert)
    (hW_lo : W.lo ≤ M.overhead.toNat) (hW_hi : M.overhead.toNat ≤ W.hi)
    (Dpole : PoleData M.overhead.toNat)
    (hres : ∀ γ ∈ Γ, MarkResidues Dpole (M.label γ) (F.scalar γ))
    (P1 : Fin 10 → Source2) (hP1_ne : ∀ idx, P1 idx ≠ 0)
    (hP1_amb : ∀ idx, let r := W.ones idx;
      P1 idx ∈ Koala7000.Plucker.TriWeightedAmbient r.D r.w r.t r.u r.A 0 (b7000 + M.overhead.toNat)
        (r.S * T7000 + M.overhead.toNat * (r.D + r.w)))
    (hP1_zero : ∀ idx (γ : K), γ ∈ Γ → ∀ s ≤ (W.ones idx).g,
      evalAt2 (sourceHasse2 0 s (P1 idx)) (M.label γ) (F.scalar γ) = 0)
    (src : Koala7000.MiddleBanks.Tested M F W)
    {S0_stat : Poly4} {H0' : Poly5}
    (hS0_ne : S0_stat ≠ 0) (hS0_Z : IsZFree S0_stat)
    (hS0_cap : HasCap4 S0_stat ((rowClass4 W.h0).1, 0))
    (hS0_wt : TrueWeightLT S0_stat (b7000 + M.overhead.toNat) p7000)
    (hH0'_ne : H0' ≠ 0)
    (hH0'_prim : ∀ p : Poly3, Irreducible p → ¬ ∀ j i, emb34 p ∣ zCoeff i (H0'.coeff j))
    (hH0'_deg : H0'.natDegree ≤ W.h0.A)
    (hH0'_cap : ∀ j, HasCap4 (H0'.coeff j) (rowClass4 W.h0))
    (hH0_van : ∀ γ ∈ Γ, MvPolynomial.eval (jetPoint M F γ) S0_stat ≠ 0 →
      ∀ r0 ≤ W.h0.g, ∀ r1 ≤ W.h0.g,
        MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r1 (hasseZ5 r0 H0'))) = 0)
    (b : Budget39 W) : Γ.card ≤ middleCap7040 := by
  classical
  have hhi : M.overhead ≤ 3951 := by omega
  have hx := b.init
  have hrow := b.copy
  have hA0 := b.hA
  let F0 := (rowClass4 W.h0).1
  have hF0_ch : Chamber4 F0 := ch_row hx.1
  have hF0_lt : F0.1 < p7000 := hx.1.2.2.2.2
  set kM := b7000 + M.overhead.toNat
  set kW := b7000 + W.hi
  set g0 := W.h0.g
  have hk_le : kM ≤ kW := Nat.add_le_add_left hW_hi b7000
  have hkM_lo : 131071 ≤ kM := by dsimp only [kM, b7000]; omega
  have hkM_hi : kM ≤ 135022 := by dsimp only [kM, b7000]; omega
  have hcs_mono : csConst kM ≤ csConst kW := by
    unfold csConst
    exact Nat.mul_le_mul (Nat.add_le_add_right hk_le 1) (Cstat_mono_mid hkM_lo hkM_hi hk_le)
  have hcp_mono : cpConst kM ≤ cpConst kW := cpConst_mono_mid hkM_hi
  let Γ_s0 : Finset K := Γ.filter fun γ => MvPolynomial.eval (jetPoint M F γ) S0_stat = 0
  let Γ_clean : Finset K := Γ \ Γ_s0
  have hclean_H0 : ∀ γ ∈ Γ_clean, ∀ r0 ≤ g0, ∀ r1 ≤ g0,
      MvPolynomial.eval (jetPoint M F γ) (specFrob (Polynomial.hasseDeriv r1 (hasseZ5 r0 H0'))) = 0 := fun γ hγ => by
    have hmem := Finset.mem_sdiff.mp hγ
    exact hH0_van γ hmem.1
      (fun h0 => hmem.2 (Finset.mem_filter.mpr ⟨hmem.1, h0⟩))
  have hstat_s0 : (Γ_s0.card : ℚ) ≤ (cpConst kW : ℚ) * (F0.1 : ℚ) ^ 2 + (csConst kW : ℚ) * (J4 F0 : ℚ) := by
    have h1 := static_surface_product_count M F hlo hhi hF0_ch hF0_lt hS0_ne hS0_cap hS0_wt
      (Finset.filter_subset _ _) (fun γ hγ => by rw [eval_staticJetPoint_eq_jetPoint M F γ hS0_Z]; exact (Finset.mem_filter.mp hγ).2)
    have hJnn : (0 : ℚ) ≤ (J4 F0 : ℚ) := by exact_mod_cast J4_nonneg hF0_ch
    have hcsQ : (csConst kM : ℚ) ≤ (csConst kW : ℚ) := by exact_mod_cast hcs_mono
    have hcpQ : (cpConst kM : ℚ) ≤ (cpConst kW : ℚ) := by exact_mod_cast hcp_mono
    exact h1.trans (add_le_add (mul_le_mul_of_nonneg_right hcpQ (sq_nonneg _))
      (mul_le_mul_of_nonneg_right hcsQ hJnn))
  have hstatic : Γ_s0.card ≤ staticPrice W := by
    have hj0 : ((J4 F0).toNat : ℚ) = (J4 F0 : ℚ) := by exact_mod_cast Int.toNat_of_nonneg (J4_nonneg hF0_ch)
    change Γ_s0.card ≤ csConst kW * (J4 F0).toNat + cpConst kW * (F0.1 * F0.1)
    rw [← Nat.cast_le (α := ℚ)]
    push_cast
    rw [hj0,add_comm]
    simpa only [sq] using hstat_s0
  let F_one (j : Fin 10) : Poly4 := sourceToPoly4 (P1 j)
  have h1p_one : ∀ j : Fin 10, Koala7000.Anchor25Q.IsOnePole (P1 j) := fun j =>
    Koala7000.Anchor25Q.isOnePole_of_rect (Koala7000.Plucker.triWeightedAmbient_le_rect _ _ _ _ _ _ _ _ (hP1_amb j))
  have hcap_one : ∀ j : Fin 10, HasCap4 (F_one j) (rowClass4 (W.ones j)) := fun j => by
    have h0 := hasCap4_of_sourceToPoly4_tight
      (Koala7000.Plucker.triWeightedAmbient_le_rect _ _ _ _ _ _ _ _ (hP1_amb j))
    refine hasCap4_mono ?_ h0
    unfold rowClass4 cap4OfRow leClass4 leCap4
    exact ⟨⟨le_rfl, min_le_left _ _, le_rfl, le_rfl⟩, le_rfl⟩
  have hne_one : ∀ j : Fin 10, F_one j ≠ 0 := fun j h0 => hP1_ne j <| by
    have h4 : Koala7000.Anchor25Q.toPoly4 (P1 j) = 0 :=
      MvPolynomial.map_injective (algebraMap (Polynomial L) BaseField)
        (IsFractionRing.injective (Polynomial L) BaseField) (by simpa [F_one, sourceToPoly4] using h0)
    rw [← Koala7000.Anchor25Q.ofPoly4_toPoly4 (h1p_one j), h4, map_zero]
  have hvan_one : ∀ (j : Fin 10) (r : ℕ), r ≤ (W.ones j).g → ∀ γ ∈ Γ,
      MvPolynomial.eval (jetPoint M F γ) (hasseZ4 r (F_one j)) = 0 := fun j r hr γ hγ => by
    rw [← sourceToPoly4_sourceHasse2_zero (h1p_one j) r]
    change MvPolynomial.aeval (jetPoint M F γ) _ = 0
    rw [aeval_jetPoint_sourceToPoly4 M F γ (Koala7000.Anchor25Q.isOnePole_sourceHasse2_zero r (h1p_one j))]
    rw [hP1_zero j γ hγ r hr, map_zero]
  have hclean : Γ_clean ⊆ Γ := Finset.sdiff_subset
  let J : Marks := fun γ => pointKer4 (jetPoint M F γ)
  let ix (j : Fin 10) : Fin 10 := if j = 5 then 4 else j
  have hir : ∀ j : Fin 10, W.ones (ix j) = W.ones j := by
    intro j
    by_cases hj : j = 5
    · subst j; exact hrow
    · simp only [ix,ite_eq_right hj]
  let D : Donors (xPlan W) Γ_clean J := {
    G := fun j => F_one (ix j)
    ne := fun j => hne_one (ix j)
    cap := fun j => by
      change HasCap4 _ (rowClass4 (W.ones j))
      rw [← hir j]
      exact hcap_one (ix j)
    van := fun j r hr γ hγ => RingHom.mem_ker.mpr
      (hvan_one (ix j) r (by rw [hir j]; exact hr) γ (hclean hγ))
    slope := by
      intro p hi ht hlt hu
      obtain ⟨hc,hn,hv⟩ := D2_partner_of_slope_prime M F hi ht hlt hu
      exact ⟨D2 p,hn,hc,fun γ hγ hp => RingHom.mem_ker.mpr
        (hv γ (hclean hγ) (RingHom.mem_ker.mp hp))⟩
    good := hx }
  obtain ⟨ho,menu⟩ := quotient_oracle cov M F hlo hmid (xPlan W) hW_lo hW_hi Dpole hres P1 hP1_ne hP1_amb
    hclean D rfl rfl
  have hW4_lt : (W.ones 4).S * T7000 + M.overhead.toNat * ((W.ones 4).D + (W.ones 4).w) < p7000 :=
    lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ hW_hi) _) b.sizes.2
  have hstart : startingPrice W Γ_clean J (D.G 4) := by
    change startingPrice W Γ_clean J (sourceToPoly4 (P1 4))
    rw [← sourceToPoly5_coeff_zero]
    exact price_source (F := F) hlo hhi hW_lo hW_hi Dpole hres (hP1_amb 4) hW4_lt hclean
  have hsubStatic : staticSubPrices W Γ_clean J (D.G 4) := by
    intro B hB f S hS
    have hsub_s : S ⊆ f.s := hS.trans (Finset.filter_subset _ _)
    have hne_S : ∀ θ ∈ S, θ ≠ 0 := fun θ hθ => (f.irr θ (hsub_s hθ)).ne_zero
    let V := (volume S).1
    have hV_ch : Chamber4 V := vol_ch S
    have hper : ∀ θ ∈ S, ((locus B J θ).card : ℚ) ≤
        (csConst kW : ℚ) * (M4 (exactClass4 θ).1 V V : ℚ) := fun θ hθ => by
      have hθ_fix := hS hθ
      obtain ⟨hθP, ha0, hu1⟩ := Finset.mem_filter.mp hθ_fix
      have hθ_irr := f.irr θ hθP
      have hθ_dvd : θ ∣ D.G 4 := f.dvd hθP
      have hθ_cap0 : HasCap4 θ ((exactClass4 θ).1, 0) :=
        (Prod.ext rfl ha0 : exactClass4 θ = ((exactClass4 θ).1, 0)) ▸ hasCap4_exactClass4 θ
      have hθ_Z : IsZFree θ := isZFree_of_hasCap4 hθ_cap0
      have hθ_Dlt : (exactClass4 θ).1.1 < p7000 :=
        lt_of_le_of_lt ((exactClass4_le_of_dvd (D.ne 4) hθ_dvd).1.1.trans
          (leClass4_exactClass4_of_hasCap4 (D.cap 4)).1.1) (hx.2.2.1 4).2.2.2.2
      have hθ_wt : TrueWeightLT θ kM p7000 := by
        obtain ⟨i0, hi0⟩ := Koala7000.StaticDiff.exists_zCoeff_ne_zero (D.ne 4)
        have hG4 : D.G 4 = (sourceToPoly5 (P1 4)).coeff 0 := (sourceToPoly5_coeff_zero (P1 4)).symm
        have hcoeff_eq : zCoeff i0 (D.G 4) = embedL4 (zvCoeff4 (P1 4) i0 0) := by
          rw [hG4, zCoeff_coeff_sourceToPoly5]
        have hzv_ne : zvCoeff4 (P1 4) i0 0 ≠ 0 := fun h0 => hi0 (by rw [hcoeff_eq, h0, map_zero])
        have hdvd_i0 : θ ∣ embedL4 (zvCoeff4 (P1 4) i0 0) := by
          rw [← hcoeff_eq]
          obtain ⟨q, hq⟩ := hθ_dvd
          refine ⟨zCoeff i0 q, ?_⟩
          rw [hq]; apply MvPolynomial.ext; intro m
          rw [Koala7000.FloorBeforeFrob.coeff_zCoeff]
          by_cases hm3 : m 3 = 0
          · rw [ite_eq_left hm3, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
            let s3 : Fin 4 →₀ ℕ := Finsupp.single (3 : Fin 4) i0
            let m1 : Fin 4 →₀ ℕ := m + s3
            have hfl1 : ∑ ab ∈ Finset.antidiagonal m1, θ.coeff ab.1 * q.coeff ab.2 =
                ∑ ab ∈ (Finset.antidiagonal m1).filter (fun ab => ab.1 3 = 0), θ.coeff ab.1 * q.coeff ab.2 := by
              symm; exact Finset.sum_filter_of_ne fun ab _ hne => hθ_Z _ (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne))
            have hfl2 : ∑ ab ∈ Finset.antidiagonal m, θ.coeff ab.1 * (zCoeff i0 q).coeff ab.2 =
                ∑ ab ∈ (Finset.antidiagonal m).filter (fun ab => ab.1 3 = 0), θ.coeff ab.1 * (zCoeff i0 q).coeff ab.2 := by
              symm; exact Finset.sum_filter_of_ne fun ab _ hne => hθ_Z _ (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne))
            change ∑ ab ∈ Finset.antidiagonal m1, θ.coeff ab.1 * q.coeff ab.2 = _
            rw [hfl1, hfl2]; symm
            refine Finset.sum_bij (fun ab _ => (ab.1, ab.2 + s3)) ?_ ?_ ?_ ?_
            · intro ab hab; obtain ⟨hs, ha⟩ := Finset.mem_filter.mp hab
              exact Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr (by dsimp only [m1]; rw [← add_assoc, Finset.mem_antidiagonal.mp hs]), ha⟩
            · intro a _ b _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (add_right_cancel h.2)
            · intro ab hab; obtain ⟨hs, ha⟩ := Finset.mem_filter.mp hab
              have hs' : ab.1 + ab.2 = m + s3 := Finset.mem_antidiagonal.mp hs
              have hb3 : ab.2 3 = i0 := by
                have h3 := congrArg (fun u : Fin 4 →₀ ℕ => u 3) hs'
                simp only [Finsupp.add_apply, s3, Finsupp.single_eq_same, ha, hm3, zero_add] at h3; exact h3
              refine ⟨(ab.1, ab.2 - s3), Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr ?_, ha⟩, Prod.ext rfl ?_⟩
              · ext j; by_cases hj : j = 3
                · subst hj; simp only [Finsupp.add_apply, Finsupp.tsub_apply, s3, Finsupp.single_eq_same, ha, hb3, hm3, Nat.sub_self]
                · have hsj : s3 j = 0 := Finsupp.single_eq_of_ne hj
                  have h3 := congrArg (fun u : Fin 4 →₀ ℕ => u j) hs'
                  simp only [Finsupp.add_apply, Finsupp.tsub_apply, hsj, Nat.sub_zero, add_zero] at h3 ⊢; exact h3
              · ext j; by_cases hj : j = 3
                · subst hj; simp only [Finsupp.add_apply, Finsupp.tsub_apply, s3, Finsupp.single_eq_same, hb3, Nat.sub_self, zero_add]
                · have hsj : s3 j = 0 := Finsupp.single_eq_of_ne hj
                  simp only [Finsupp.add_apply, Finsupp.tsub_apply, hsj, Nat.sub_zero, add_zero]
            · intro ab hab; obtain ⟨hs, ha⟩ := Finset.mem_filter.mp hab
              have hb3 : ab.2 3 = 0 := by have := congrArg (fun u : Fin 4 →₀ ℕ => u 3) (Finset.mem_antidiagonal.mp hs); simp [ha, hm3] at this; exact this
              rw [Koala7000.FloorBeforeFrob.coeff_zCoeff, ite_eq_left hb3]
          · rw [ite_eq_right hm3]; symm; rw [MvPolynomial.coeff_mul]
            refine Finset.sum_eq_zero fun ab hab => ?_
            rw [Koala7000.FloorBeforeFrob.coeff_zCoeff]
            by_cases hb3 : ab.2 3 = 0
            · have ha3 : ab.1 3 ≠ 0 := fun h0 => hm3 (by have := congrArg (fun u : Fin 4 →₀ ℕ => u 3) (Finset.mem_antidiagonal.mp hab); simp [h0, hb3] at this; exact this.symm)
              rw [show θ.coeff ab.1 = 0 from by by_contra hne; exact ha3 (hθ_Z _ (MvPolynomial.mem_support_iff.mpr hne)), zero_mul]
            · rw [ite_eq_right hb3, mul_zero]
        obtain ⟨Q_L, c_L, hc_L, hQ_eq, hQ_bd⟩ :=
          trueWeightLT_of_dvd_zvCoeff4 (by change 2 ≤ b7000 + M.overhead.toNat; unfold b7000; omega)
            (hP1_amb 4) hzv_ne hθ_Z hθ_irr.ne_zero hdvd_i0
        exact ⟨Q_L, c_L, hc_L, hQ_eq, fun m hm => (hQ_bd m hm).trans hW4_lt⟩
      have hRE : 1 ≤ θ.degreeOf 2 := by
        have hne_s : θ.support.Nonempty := MvPolynomial.support_nonempty.mpr hθ_irr.ne_zero
        obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup' hne_s (fun s : Fin 4 →₀ ℕ => s 2)
        have h1 : m 2 = (exactClass4 θ).1.2.2.1 := by
          change m 2 = θ.support.sup (fun s : Fin 4 →₀ ℕ => s 2)
          rw [← Finset.sup'_eq_sup hne_s]; exact hmax.symm
        rw [MvPolynomial.degreeOf_eq_sup]; have := Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 2) hm; omega
      have hcnt := static_surface_irred_count M F hlo hhi (chamber4_exactClass4 θ) hu1 hθ_Dlt
        hθ_irr hθ_cap0 hRE hθ_wt
        (Γ_R := locus B J θ)
        (fun γ hγ => hclean (hB (Finset.mem_filter.mp hγ).1))
        (fun γ hγ => by
          rw [eval_staticJetPoint_eq_jetPoint M F γ hθ_Z]
          exact RingHom.mem_ker.mp (Finset.mem_filter.mp hγ).2)
      have hθ_leV : leCap4 (exactClass4 θ).1 V := (vol_single hne_S hθ).1
      have hθc := chamber4_exactClass4 θ
      have hJ_le_M : J4 (exactClass4 θ).1 ≤ M4 (exactClass4 θ).1 V V := by
        rw [← M4_diag]
        calc M4 (exactClass4 θ).1 (exactClass4 θ).1 (exactClass4 θ).1
            ≤ M4 (exactClass4 θ).1 (exactClass4 θ).1 V := M4_mono_right hθc hθc hθ_leV
          _ = M4 (exactClass4 θ).1 V (exactClass4 θ).1 := M4_symm23 _ _ _
          _ ≤ M4 (exactClass4 θ).1 V V := M4_mono_right hθc hV_ch hθ_leV
      have hcsQ : (csConst kM : ℚ) ≤ (csConst kW : ℚ) := by exact_mod_cast hcs_mono
      have hJnn : (0 : ℚ) ≤ (J4 (exactClass4 θ).1 : ℚ) := by exact_mod_cast J4_nonneg hθc
      have hJ_le_MV : (J4 (exactClass4 θ).1 : ℚ) ≤ (M4 (exactClass4 θ).1 V V : ℚ) := by exact_mod_cast hJ_le_M
      exact hcnt.trans (mul_le_mul hcsQ hJ_le_MV hJnn (Nat.cast_nonneg _))
    have hM_lin : ∀ c : Cap4, M4 c V V =
        (c.1 : ℤ) * M4 (eAxis 0).1 V V + (c.2.1 : ℤ) * M4 (eAxis 1).1 V V +
        (c.2.2.1 : ℤ) * M4 (eAxis 2).1 V V + (c.2.2.2 : ℤ) * M4 (eAxis 3).1 V V := fun c => by
      unfold M4 M4Z cap4Z eAxis; dsimp; ring
    have hsum_M : ∑ θ ∈ S, (M4 (exactClass4 θ).1 V V : ℚ) = (J4 V : ℚ) := by
      rw [← M4_diag]
      have hsum_int : ∑ θ ∈ S, M4 (exactClass4 θ).1 V V = M4 V V V := by
        rw [Finset.sum_congr rfl fun θ _ => hM_lin (exactClass4 θ).1]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
        have h0 := coord_vol S hne_S 0
        have h1 := coord_vol S hne_S 1
        have h2 := coord_vol S hne_S 2
        have h3 := coord_vol S hne_S 3
        change V.1 = ∑ θ ∈ S, (exactClass4 θ).1.1 at h0
        change V.2.1 = ∑ θ ∈ S, (exactClass4 θ).1.2.1 at h1
        change V.2.2.1 = ∑ θ ∈ S, (exactClass4 θ).1.2.2.1 at h2
        change V.2.2.2 = ∑ θ ∈ S, (exactClass4 θ).1.2.2.2 at h3
        conv_rhs => rw [hM_lin V, h0, h1, h2, h3]
        simp only [Nat.cast_sum]
      exact_mod_cast hsum_int
    have htot : ((loci B J S).card : ℚ) ≤ (csConst kW : ℚ) * (J4 V : ℚ) := by
      have hbi : ((loci B J S).card : ℚ) ≤ ∑ θ ∈ S, ((locus B J θ).card : ℚ) := by
        exact_mod_cast Finset.card_biUnion_le
      refine hbi.trans ((Finset.sum_le_sum hper).trans ?_)
      rw [← Finset.mul_sum, hsum_M]
    have hJV : ((J4 V).toNat : ℚ) = (J4 V : ℚ) := by exact_mod_cast Int.toNat_of_nonneg (J4_nonneg hV_ch)
    rw [← Nat.cast_le (α := ℚ)]
    push_cast
    rw [hJV]
    exact htot
  have hsymmetric := lastCut_of_symmetric (F := F) hclean hA0 hH0'_ne hH0'_prim
    hH0'_deg hH0'_cap hclean_H0
  have hresidual : staticPrice W + Γ_clean.card ≤ middleCap7040 := by

    have cb : Carrier M F W Γ_clean D := by
      refine ⟨⟨rfl,hrow,hstart,hsubStatic,ho⟩,menu,⟨hsymmetric,by simp,?_⟩,?_⟩
      · intro B hs σ n d hd hv
        exact estimates M F hlo hhi Dpole hres h22J
          (R := {pricing (xPlan W) with fl := n, depth := d})
          hd hk_le (ch_row hx.1) (ch_row hx.2.1)
          hH0'_ne hH0'_prim hH0'_deg hH0'_cap (hs.trans hclean)
          (fun γ hγ => hclean_H0 γ (hs hγ)) hv
      · intro s h
        exact detected_of_tested (F := F) hlo hhi hW_lo hW_hi Dpole hres hclean src h.1 h.2
    exact complete_count cb.init (cb.paid b.plain)
      (b.hard M F Γ_clean D hlo hmid hW_lo hW_hi hclean cb)
  have hu : Γ ⊆ Γ_s0 ∪ Γ_clean := by
    intro γ hγ
    by_cases h : γ ∈ Γ_s0
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hγ,h⟩)
  exact (Finset.card_le_card hu).trans ((Finset.card_union_le _ _).trans
    ((Nat.add_le_add_right hstatic _).trans hresidual))

end
end Koala7000.Cascade26A
