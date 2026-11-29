import ProximityPrize.SubmissionBinaryLower.ExteriorNativePoints6407
import ProximityPrize.SubmissionBinaryLower.QuarticPencil6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407QuarticPencil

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

theorem zero_first_impossible (D : KerD45Data)
    (load : 2*D.W_F-6*wY+2 < ∑ i∈D.Az,2*D.k i)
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
  have hdvd : ∀ i∈D.Az, (X-C (BinaryIRSProfile.domain i))^(2*D.k i)∣(R*S)^2 := by
    intro i hi
    set x := BinaryIRSProfile.domain i
    have hd1 : (X-C x)^(2*D.k i-1)∣(R*S)^2 := by
      rw [←hRS_sq]
      exact dvd_mul_of_dvd_right (D.pow_dvd_f1_eval_P i hi) R
    have o := (le_rootMultiplicity_iff hRS_ne).mpr hd1
    have nr : R*S≠0 := fun h => hRS_ne (by simp [h])
    have even : ((R*S)^2).rootMultiplicity x=2*(R*S).rootMultiplicity x := by
      rw [sq,rootMultiplicity_mul (mul_ne_zero nr nr)]
      omega
    exact (le_rootMultiplicity_iff hRS_ne).mp (by omega)
  have h := sum_ord_le_natDegree_of_dvd D.Az BinaryIRSProfile.domain BinaryIRSProfile.domain.injective
    ((R*S)^2) hRS_ne _ hdvd
  exact (Nat.not_le_of_gt load) (h.trans hRS_deg)

theorem det_excess (D : KerD45Data)
    (load : 3*D.W_F-8*wY+1<2*(∑ i : I,detOrd (D.k i))) : D.detM=0 := by
  by_contra ne
  have total := sum_ord_le_natDegree_of_dvd Finset.univ (fun i : I => BinaryIRSProfile.domain i^2)
    domain_sq_injective D.detM ne _ (fun i _ => D.pow_dvd_detM i)
  have deg := D.two_mul_natDegree_detM_le
  omega

theorem native_plane (D : KerD45Data)
    (detLoad : 3*D.W_F-8*wY+1<2*(∑ i : I,detOrd (D.k i)))
    (fitLoad : 2*D.W_F-6*wY+2 < ∑ i∈D.Az,2*D.k i) :
    ∃ p c b : K[X],p≠0 ∧ ∀ j : Fin 3,p*D.Pj j+c*D.Cj j+b*D.Bj j=0 := by
  obtain ⟨p,c,b,ne,cop,rel⟩ := D.exists_coprime_syzygy (det_excess D detLoad)
  have pn : p≠0 := by
    intro hz
    subst p
    exact zero_first_impossible D fitLoad (ne.resolve_left (not_not.mpr rfl))
      (fun d => cop d (dvd_zero _)) (fun j => by simpa using rel j)
  exact ⟨p,c,b,pn,rel⟩

private theorem coefficient_relation (D : KerD45Data)
    (p c b : K[X]) (syz : ∀ i : Fin 3,p*D.Pj i+c*D.Cj i+b*D.Bj i=0) (i : Fin 3) :
    p.comp (X^2)*(D.Pj i).comp (X^2)=c.comp (X^2)*D.gj i+
      (b.comp (X^2)+X*c.comp (X^2))*(D.gj i).derivative := by
  have s := congrArg (fun f : K[X] => f.comp (X^2)) (syz i)
  simp only [add_comp,mul_comp,zero_comp] at s
  rw [B6407ExteriorNative.gj_derivative]
  unfold KerD45Data.gj
  have two : (2:K[X])=0 := CharP.cast_eq_zero _ 2
  linear_combination s-two*(c.comp (X^2)*(D.Cj i).comp (X^2)+
    b.comp (X^2)*(D.Bj i).comp (X^2)+X*c.comp (X^2)*(D.Bj i).comp (X^2))

private theorem slope_eval {L : Type} [Field L] (j : K[X]→+*L) (D : KerD45Data) (y : L) :
    (D.f1.map j).eval y=∑ i : Fin 3,j (D.gj i)*y^(2*i.val) := by
  rw [D.f1_eq_sum,Polynomial.map_sum,←coe_evalRingHom,map_sum]
  simp only [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
    coe_evalRingHom,eval_mul,eval_C,eval_pow,eval_X]

private theorem free_eval {L : Type} [Field L] (j : K[X]→+*L) (D : KerD45Data) (y : L) :
    (D.f0.map j).eval y=
      ∑ i : Fin 3,(j ((D.Pj i).comp (X^2))+j (D.gj i).derivative*y)*y^(2*i.val) := by
  rw [D.f0_eq_sum,Polynomial.map_sum,←coe_evalRingHom,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,
    Polynomial.map_X,coe_evalRingHom,eval_add,eval_mul,eval_C,eval_pow,eval_X,
    B6407ExteriorNative.gj_derivative,pow_succ]
  ring

private theorem free_times_first {L : Type} [Field L] (j : K[X]→+*L)
    (D : KerD45Data) (p c b : K[X])
    (syz : ∀ i : Fin 3,p*D.Pj i+c*D.Cj i+b*D.Bj i=0) (y : L) :
    j (p.comp (X^2))*(D.f0.map j).eval y =
    j (c.comp (X^2))*(∑ i : Fin 3,j (D.gj i)*y^(2*i.val))+
      (j (b.comp (X^2)+X*c.comp (X^2))+j (p.comp (X^2))*y)*
        (∑ i : Fin 3,j (D.gj i).derivative*y^(2*i.val)) := by
  rw [free_eval j D y]
  simp_rw [Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have eq := congrArg j (coefficient_relation D p c b syz i)
  simp only [map_mul,map_add] at eq ⊢
  linear_combination (y^(2*i.val))*eq

private theorem common_root_impossible {L : Type} [Field L] (j : K[X]→+*L)
    (ji : Function.Injective j) (D : KerD45Data) (y : L)
    (f0 : (D.f0.map j).eval y=0) (f1 : (D.f1.map j).eval y=0) : False := by
  have rr : resultant (D.f0.map j) (D.f1.map j) 5 4=0 :=
    P64Resultant.fixed_resultant_eq_zero_of_common_root
      (P:=D.f0.map j) (H:=D.f1.map j) (m:=5) (n:=4) (y:=y)
      (natDegree_map_le.trans D.f0_natDegree_le)
      (natDegree_map_le.trans (le_of_eq D.f1_natDegree_eq)) (by decide) f0 f1
  have eq : resultant (D.f0.map j) (D.f1.map j) 5 4=j D.ResY := by
    unfold ResY
    exact Polynomial.resultant_map_map D.f0 D.f1 5 4 j
  have rz : j D.ResY=0 := eq.symm.trans rr
  have zz : D.ResY=0 := ji (rz.trans (map_zero j).symm)
  exact D.ResY_ne_zero zz

/-- A native coefficient plane with nonzero first component rules out a
common root of the slope quartic and its spatial derivative. -/
theorem no_pencil_root {L : Type} [Field L] (j : K[X]→+*L) (ji : Function.Injective j)
    (D : KerD45Data)
    (p c b : K[X]) (pn : p≠0) (syz : ∀ i : Fin 3,p*D.Pj i+c*D.Cj i+b*D.Bj i=0)
    (y : L)
    (h : (∑ i : Fin 3,j (D.gj i)*y^(2*i.val))=0)
    (hx : (∑ i : Fin 3,j (D.gj i).derivative*y^(2*i.val))=0) : False := by
  have p0 : p.comp (X^2)≠0 := fun e => pn ((comp_X_sq_eq_zero_iff p).mp e)
  have nz : j (p.comp (X^2))≠0 := fun e => p0 (ji (e.trans (map_zero j).symm))
  have eq := free_times_first j D p c b syz y
  rw [h,hx,mul_zero,mul_zero,add_zero] at eq
  exact common_root_impossible j ji D y ((mul_eq_zero.mp eq).resolve_left nz) ((slope_eval j D y).trans h)

end ProximityPrize.SubmissionBinaryLower.B6407QuarticPencil
