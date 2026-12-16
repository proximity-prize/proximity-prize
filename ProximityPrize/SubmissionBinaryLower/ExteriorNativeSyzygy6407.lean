import ProximityPrize.SubmissionBinaryLower.GroupOfExteriorRootCount6407
import ProximityPrize.SubmissionBinaryLower.GroupOfHardScalarResidual6407
import ProximityPrize.SubmissionBinaryLower.GroupOfPrefixFiniteChart6407
import ProximityPrize.SubmissionBinaryLower.Binary6407Table4Common
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ExteriorNative

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6407Table4Common B6402HardFactor
open B6407HybridP64 (A linePow)
open B6407Table4Common.KerD45Data
open B6407HardScalarResidual (fits)
open B6401PointSurplus (twOrdGE_evalZLocal_sum evalZContact_sum_kerD)
open B6401FactorBound (cLiftZ evalZContact_cLiftZ)
open B6401ListAndMCA (evalZBiPoly)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

private lemma isCoprime_of_forall_dvd_isUnit_poly {L : Type*} [Field L] [DecidableEq L]
    {a b : L[X]} (h : ∀ d : L[X], d ∣ a → d ∣ b → IsUnit d) : IsCoprime a b := by
  have hu := h (EuclideanDomain.gcd a b) (EuclideanDomain.gcd_dvd_left a b) (EuclideanDomain.gcd_dvd_right a b)
  obtain ⟨u, hu'⟩ := hu
  have hbez := EuclideanDomain.gcd_eq_gcd_ab a b
  rw [← hu'] at hbez
  refine ⟨EuclideanDomain.gcdA a b * (u⁻¹ : L[X]ˣ), EuclideanDomain.gcdB a b * (u⁻¹ : L[X]ˣ), ?_⟩
  calc EuclideanDomain.gcdA a b * ↑u⁻¹ * a + EuclideanDomain.gcdB a b * ↑u⁻¹ * b
      = (a * EuclideanDomain.gcdA a b + b * EuclideanDomain.gcdB a b) * ↑u⁻¹ := by ring
    _ = ↑u * ↑u⁻¹ := by rw [← hbez]
    _ = 1 := Units.mul_inv u

theorem p_zero_impossible (D : KerD45Data) (wf : D.W_F=5510000) (uniform : ∀ i,D.k i=2)
    {c b : K[X]} (hne : c≠0 ∨ b≠0)
    (hcop : ∀ d : K[X],d∣c → d∣b → IsUnit d)
    (hsyz : ∀ j : Fin 3,c*D.Cj j+b*D.Bj j=0) : False := by
  have hcb_cop : IsCoprime c b := isCoprime_of_forall_dvd_isUnit_poly hcop
  have hK : ∀ j : Fin 3, ∃ aux : K[X], D.Cj j = b * aux ∧ D.Bj j = c * aux := by
    intro j
    have heq : c * D.Cj j = b * D.Bj j := by
      have h := hsyz j
      have hadd := congrArg (· + b * D.Bj j) h
      have hc := CharTwo.add_self_eq_zero (b * D.Bj j)
      linear_combination hadd - hc
    by_cases hb0 : b = 0
    · subst hb0
      have hc0 : c ≠ 0 := hne.resolve_right (by simp)
      rw [zero_mul] at heq
      have hC0 : D.Cj j = 0 := (mul_eq_zero.mp heq).resolve_left hc0
      -- c is a unit since gcd(c, 0) = 1!
      have hc_u : IsUnit c := hcop c dvd_rfl (dvd_zero c)
      obtain ⟨u, rfl⟩ := hc_u
      exact ⟨(u⁻¹ : K[X]ˣ) * D.Bj j, by rw [hC0, zero_mul], by rw [← mul_assoc, Units.mul_inv, one_mul]⟩
    · have hb_dvd : b ∣ D.Cj j := hcb_cop.symm.dvd_of_dvd_mul_left ⟨D.Bj j, heq⟩
      rcases hb_dvd with ⟨aux, hK⟩
      refine ⟨aux, hK, ?_⟩
      apply mul_left_cancel₀ hb0
      rw [← heq, hK]; ring
  let Kj : Fin 3 → K[X] := fun j => Classical.choose (hK j)
  have hKj : ∀ j : Fin 3, D.Cj j = b * Kj j ∧ D.Bj j = c * Kj j := fun j => Classical.choose_spec (hK j)
  let R : K[X] := b.comp (X ^ 2) + X * c.comp (X ^ 2)
  have hR_ne : R ≠ 0 := by
    intro h0; rcases (even_odd_pair_eq_zero_iff b c).mp h0 with ⟨rfl, rfl⟩
    exact hne.elim (fun h => h rfl) (fun h => h rfl)
  have hgj_eq : ∀ j : Fin 3, D.gj j = R * (Kj j).comp (X ^ 2) := by
    intro j; unfold gj R
    rw [(hKj j).1, (hKj j).2, mul_comp, mul_comp]; ring
  have hR_deg : R.natDegree ≤ D.W_F + 1 - 5 * wY := by
    have hg2 : D.gj 2 = R * (Kj 2).comp (X ^ 2) := hgj_eq 2
    have hK2_ne : (Kj 2).comp (X ^ 2) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hg2; exact D.g2_ne_zero hg2
    have hle : R.natDegree ≤ (D.gj 2).natDegree := by
      rw [hg2, natDegree_mul hR_ne hK2_ne]; omega
    exact hle.trans (D.natDegree_gj_le 2)
  let S : K[X] := ∑ j : Fin 3, sqrtPoly (Kj j) * D.P ^ j.val
  have hRS_sq : R * D.f1.eval D.P = (R * S) ^ 2 := by
    have hf1_eq : D.f1.eval D.P = R * S ^ 2 := by
      have hev_sum : D.f1.eval D.P = ∑ j : Fin 3, (C (D.gj j) * X ^ (2 * j.val)).eval D.P := by
        rw [D.f1_eq_sum]; exact map_sum (Polynomial.evalRingHom D.P) _ _
      rw [hev_sum]
      have hS2 : S ^ 2 = ∑ j : Fin 3, (Kj j).comp (X ^ 2) * D.P ^ (2 * j.val) := by
        dsimp only [S]
        have h2p : (2 : K[X]) = 0 := CharTwo.two_eq_zero
        have hfr : ∀ (f : Fin 3 → K[X]), (∑ j : Fin 3, f j) ^ 2 = ∑ j : Fin 3, f j ^ 2 := fun f => by
          rw [Fin.sum_univ_three, Fin.sum_univ_three]
          calc (f 0 + f 1 + f 2) ^ 2
              = f 0 ^ 2 + f 1 ^ 2 + f 2 ^ 2 + 2 * (f 0 * f 1 + f 0 * f 2 + f 1 * f 2) := by ring
            _ = f 0 ^ 2 + f 1 ^ 2 + f 2 ^ 2 := by rw [h2p]; ring
        rw [hfr]; apply Finset.sum_congr rfl; intro j _
        rw [mul_pow, sqrtPoly_sq, ← pow_mul, mul_comm j.val 2]
      rw [hS2, Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
      rw [eval_mul, eval_C, eval_pow, eval_X, hgj_eq j]; ring
    rw [hf1_eq]; ring
  have hRS_ne : (R * S) ^ 2 ≠ 0 := by rw [← hRS_sq]; exact mul_ne_zero hR_ne D.f1_eval_P_ne_zero
  have hRS_deg : ((R * S) ^ 2).natDegree ≤ 2 * D.W_F - 6 * wY + 2 := by
    rw [← hRS_sq, natDegree_mul hR_ne D.f1_eval_P_ne_zero]
    have h1 := hR_deg; have h2 := D.natDegree_f1_eval_P_le; have h5 := D.hWF_lo
    omega
  have h2a_le : 2 * D.a1 + 4 * D.a2 + 6 * D.a3 ≤ 2 * D.W_F - 6 * wY + 2 := by
    have hdvd_even : ∀ i ∈ D.Az, (X - C (BinaryIRSProfile.domain i)) ^ (2 * D.k i) ∣ (R * S) ^ 2 := by
      intro i hi
      set x0 := BinaryIRSProfile.domain i
      have hd1 : (X - C x0) ^ (2 * D.k i - 1) ∣ (R * S) ^ 2 := by
        rw [← hRS_sq]; exact dvd_mul_of_dvd_right (D.pow_dvd_f1_eval_P i hi) R
      have hrm1 : 2 * D.k i - 1 ≤ ((R * S) ^ 2).rootMultiplicity x0 :=
        (le_rootMultiplicity_iff hRS_ne).mpr hd1
      have hne_RS : R * S ≠ 0 := fun h0 => hRS_ne (by simp [h0])
      have hrm_ev : ((R * S) ^ 2).rootMultiplicity x0 = 2 * (R * S).rootMultiplicity x0 := by
        rw [sq, rootMultiplicity_mul (mul_ne_zero hne_RS hne_RS)]; omega
      have hrm2 : 2 * D.k i ≤ ((R * S) ^ 2).rootMultiplicity x0 := by omega
      exact (le_rootMultiplicity_iff hRS_ne).mp hrm2
    have hsum : 2 * D.a1 + 4 * D.a2 + 6 * D.a3 ≤ ∑ i ∈ D.Az, (2 * D.k i) := by
      have hrew : 2 * D.a1 + 4 * D.a2 + 6 * D.a3 =
          ∑ i ∈ D.Az, ((if D.k i = 1 then 2 else 0) + (if D.k i = 2 then 4 else 0) + (if 3 ≤ D.k i then 6 else 0)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
        unfold a1 a2 a3; ring
      rw [hrew]; apply Finset.sum_le_sum; intro i _; split_ifs <;> omega
    exact hsum.trans ((sum_ord_le_natDegree_of_dvd D.Az BinaryIRSProfile.domain BinaryIRSProfile.domain.injective
      ((R * S) ^ 2) hRS_ne _ hdvd_even).trans hRS_deg)
  have a1 : D.a1=0 := by simp [KerD45Data.a1,uniform]
  have a2 : D.a2=D.Az.card := by simp [KerD45Data.a2,uniform]
  have a3 : D.a3=0 := by simp [KerD45Data.a3,uniform]
  rw [a1,a2,a3,wf] at h2a_le
  have ha : 1479061≤ D.Az.card := le_trans (by decide : 1479061 ≤ B6407HybridP64.A) D.hAz_card
  norm_num [wY] at h2a_le
  omega

theorem det_zero (D : KerD45Data) (wf : D.W_F=5510000) (uniform : ∀ i,D.k i=2) :
    D.detM=0 := by
  by_contra nd
  have v := sum_ord_le_natDegree_of_dvd Finset.univ (fun i : I => BinaryIRSProfile.domain i^2)
    domain_sq_injective D.detM nd _ (fun i _ => D.pow_dvd_detM i)
  have sum : (∑ i : I,detOrd (D.k i))=4194304 := by
    simp [uniform,KerD45Data.detOrd,BinaryIRSProfile.card_index]
  rw [sum] at v
  have p := D.two_mul_natDegree_detM_le
  rw [wf] at p
  norm_num [wY] at p
  omega

noncomputable def makeData {u : I→ K} (F₀ : ContactPoly K)
    (f : Model u (fun _=>0) 1) (lift : f.F=cLiftZ F₀) (wf : f.WF=5510000)
    (res : resultant (F₀.coeff 0) (F₀.coeff 1) 5 4≠0)
    (P : K[X]) (pd : P.natDegree≤ wY) (pa : A≤(fits u P).card) (root : evalContact F₀ P=0) :
    KerD45Data := by
  let fc (e : KerDIdx wY f.WF 1) := (f.fc e).eval 0
  have eq₀ : evalZContact f.F 0=F₀ := by rw [lift,evalZContact_cLiftZ]
  have eq : F₀=∑ e,cC (fc e)*kerDBasisPoly e.val := by
    rw [←eq₀,f.eq,evalZContact_sum_kerD]
  have quart : (F₀.coeff 1).natDegree=4 := by
    rw [←B6407MixedRegular.mapCPoly_coeff_degree _ C_injective F₀ 1]
    change ((cLiftZ F₀).coeff 1).natDegree=4
    rw [←lift,f.quartic]
  exact {
    W_F:=f.WF
    hWF_lo:=by rw [wf]; decide
    hWF_hi:=by rw [wf]; decide
    f_coord:=fc
    y:=u
    k:=f.k
    hvan:=fun i => by
      have t := twOrdGE_evalZLocal_sum (BinaryIRSProfile.domain i)
        (linePow u (fun _=>0) 1 i) f.fc 0 (f.ord i)
      simpa only [B6407HybridP64.eval_linePow,mul_zero,add_zero] using t
    P:=P
    hPdeg:=pd
    Az:=fits u P
    hAz_card:=pa
    hagree:=fun i hi => (Finset.mem_filter.mp hi).2
    hFvan:=by rw [←eq]; exact root
    hf1_deg:=by rw [←eq]; exact quart
    hRes_ne:=by rw [←eq]; exact res }

theorem makeData_factor {u : I→ K} (F₀ : ContactPoly K)
    (f : Model u (fun _=>0) 1) (lift : f.F=cLiftZ F₀) (wf : f.WF=5510000)
    (res : resultant (F₀.coeff 0) (F₀.coeff 1) 5 4≠0)
    (P : K[X]) (pd : P.natDegree≤ wY) (pa : A≤(fits u P).card) (root : evalContact F₀ P=0) :
    (makeData F₀ f lift wf res P pd pa root).F=F₀ := by
  unfold KerD45Data.F
  change (∑ e,cC ((f.fc e).eval 0)*kerDBasisPoly e.val)=F₀
  rw [←evalZContact_sum_kerD,←f.eq,lift,evalZContact_cLiftZ]


private theorem syzygy_for_family (T : Finset (K[X])) (size : 2≤ T.card)
    (mk : ∀ P∈T,KerD45Data) (wfs : ∀ P h,(mk P h).W_F=5510000)
    (uniform : ∀ P h i,(mk P h).k i=2) (atP : ∀ P h,(mk P h).P=P)
    (same : ∀ P Q hP hQ j,(mk P hP).Pj j=(mk Q hQ).Pj j ∧
      (mk P hP).Cj j=(mk Q hQ).Cj j ∧ (mk P hP).Bj j=(mk Q hQ).Bj j) :
    ∃ (P : K[X]) (hp : P∈T), Nonempty (KerD45Syzygy (mk P hp)) := by
  obtain ⟨P,hP⟩ := Finset.card_pos.mp (show 0< T.card by omega)
  let D := mk P hP
  obtain ⟨p,c,b,hne,hcop,hsyz⟩ := D.exists_coprime_syzygy (det_zero D (wfs P hP) (uniform P hP))
  have pn : p≠0 := by
    intro z
    subst p
    exact p_zero_impossible D (wfs P hP) (uniform P hP) (hne.resolve_left (not_not.mpr rfl))
      (fun d => hcop d (dvd_zero _)) (fun j => by simpa using hsyz j)
  let δ := p.comp (X^2)
  have δn : δ≠0 := fun e => pn ((comp_X_sq_eq_zero_iff p).mp e)
  have escape : ∃ Q∈T,δ*Q+b.comp (X^2)+X*c.comp (X^2)≠0 := by
    by_contra! all
    have sub : T⊆{P} := by
      intro Q hQ
      have eql : δ*(Q-P)=0 := by linear_combination all Q hQ-all P hP
      exact Finset.mem_singleton.mpr (sub_eq_zero.mp ((mul_eq_zero.mp eql).resolve_left δn))
    have cap := (Finset.card_le_card sub).trans_eq (Finset.card_singleton P)
    omega
  obtain ⟨Q,hQ,no⟩ := escape
  have transfer (j : Fin 3) : p*(mk Q hQ).Pj j+c*(mk Q hQ).Cj j+b*(mk Q hQ).Bj j=0 := by
    obtain ⟨eqP,eqC,eqB⟩ := same P Q hP hQ j
    rw [←eqP,←eqC,←eqB]
    exact hsyz j
  refine ⟨Q,hQ,⟨⟨p,c,b,pn,hcop,transfer,?_⟩⟩⟩
  rwa [atP]

/-- Extract a single primitive plane syzygy from the actual 6407 uniform
stress model and choose a witness with nonzero U on its polynomial graph. -/
theorem native_syzygy {u : I→ K} (F₀ : ContactPoly K)
    (f : Model u (fun _=>0) 1) (lift : f.F=cLiftZ F₀) (wf : f.WF=5510000)
    (uniform : ∀ i,f.k i=2)
    (res : resultant (F₀.coeff 0) (F₀.coeff 1) 5 4≠0)
    (T : Finset (K[X])) (size : 2≤ T.card)
    (pd : ∀ P∈T,P.natDegree≤ wY) (pa : ∀ P∈T,A≤(fits u P).card)
    (root : ∀ P∈T,evalContact F₀ P=0) :
    ∃ (P : K[X]) (hp : P∈T), Nonempty (KerD45Syzygy (makeData F₀ f lift wf res P (pd P hp) (pa P hp) (root P hp))) := by
  let mk (Q : K[X]) (hQ : Q∈T) := makeData F₀ f lift wf res Q (pd Q hQ) (pa Q hQ) (root Q hQ)
  apply syzygy_for_family T size mk (fun _ _ => wf) (fun _ _ => uniform) (fun _ _ => rfl)
  intro P Q hP hQ j
  refine ⟨?_,?_,?_⟩ <;> simp only [KerD45Data.Pj,KerD45Data.Cj,KerD45Data.Bj,mk,makeData]

end ProximityPrize.SubmissionBinaryLower.B6407ExteriorNative
