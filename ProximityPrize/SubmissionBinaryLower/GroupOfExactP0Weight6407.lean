import ProximityPrize.SubmissionBinaryLower.QuarticPencil6407
import ProximityPrize.SubmissionBinaryLower.GroupOfZeroMiddleLabels6407
import ProximityPrize.SubmissionBinaryLower.GroupOfTerminalNativeResultant6407
import ProximityPrize.SubmissionBinaryLower.GroupOfWeightedResultant
import ProximityPrize.SubmissionBinaryLower.GroupOfGradedTailInterpolation6407
import ProximityPrize.SubmissionBinaryLower.GroupOfHomogeneousShearResultant6407
import ProximityPrize.SubmissionBinaryLower.GroupOfGradedShearLine6407
import ProximityPrize.SubmissionBinaryLower.Binary6407Table4Common

-- Source unit QuarticPencilNative6407.lean
section UnitOfQuarticPencilNative6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407QuarticPencil

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401ResLineOrd B6401QuotInterp B6402PrimarySystem B6402HardFactor
open B6407HybridP64 (A linePow)
open P64LineOrder
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "R" => Polynomial K
local notation (priority := high) "X" => Polynomial.X


private theorem shifted_constant {L : Type*} [Field L] (p : BiPoly (Polynomial L))
    (x : L) (y : L[X]) :
    (p.eval (C y)).comp (X+C (C x))=(lineShift p x y).coeff 0 := by
  change _=((p.comp (X+C (C y))).map (compRingHom (X+C (C x)))).coeff 0
  rw [coeff_map,coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_X,eval_C,zero_add]
  rfl








end ProximityPrize.SubmissionBinaryLower.B6407QuarticPencil
end UnitOfQuarticPencilNative6407

-- Source unit QuarticPencilPlane6407.lean
section UnitOfQuarticPencilPlane6407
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








end ProximityPrize.SubmissionBinaryLower.B6407QuarticPencil
end UnitOfQuarticPencilPlane6407

-- Source unit TangentCapture6407.lean
section UnitOfTangentCapture6407
set_option Elab.async false

-- merged module QuarticPencilLabels6407
section Merged_QuarticPencilLabels6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407QuarticPencil

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401ResLineOrd B6401QuotInterp B6402HardFactor B6402MixedDegree
open B6407Table4Common B6407Table4Common.KerD45Data P64LineOrder
open B6407HybridP64 (A linePow BadOn6407)
open B6401ListAndMCA (evalZBiPoly)
open B6401PointSurplus (resY_f0_f1_ne_zero_of_irred_deg1)
open B6401FactorBound (resultant_54_ne_zero card_evalZBiPoly_natDegree_lt_le
  card_evalZ_poly_eq_zero_le degZ_resultant_biPoly_le)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 1800
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "R" => Polynomial K
local notation (priority := high) "X" => Polynomial.X





attribute [local irreducible] B6407ZeroMiddle.retained_data





end ProximityPrize.SubmissionBinaryLower.B6407QuarticPencil

end Merged_QuarticPencilLabels6407

-- merged module OffPlaneTangent6407
section Merged_OffPlaneTangent6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407OffPlaneTangent

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401ContactKerD B6401QuotInterp B6401KerDOrders B6407Table4Common B6407Table4Common.KerD45Data
open B6407Prefix
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

noncomputable def shifted (p c b : K[X]) (x y : K) : K[X] := b+C x*c+C y*p

/-- The shifted syzygy identity does not require a nonzero witness evaluation. -/
private theorem shifted_syzygy (D : KerD45Data) (p c b : K[X])
    (syz : ∀ j : Fin 3,p*D.Pj j+c*D.Cj j+b*D.Bj j=0) (x y : K) (j : Fin 3) :
    p*D.A0sh y j+c*D.A1sh x y j+shifted p c b x y*D.Bsh y j=0 := by
  have h0 := syz 0; have h1 := syz 1; have h2 := syz 2
  fin_cases j
  · simp only [KerD45Data.A0sh,KerD45Data.A1sh,KerD45Data.Bsh,shifted,Fin.val_zero]
    have hz1 := CharTwo.add_self_eq_zero (C y*p*(D.Bj 0+C (y^2)*D.Bj 1+C (y^4)*D.Bj 2))
    have hz2 := CharTwo.add_self_eq_zero (C x*c*(D.Bj 0+C (y^2)*D.Bj 1+C (y^4)*D.Bj 2))
    linear_combination h0+C (y^2)*h1+C (y^4)*h2+hz1+hz2
  · simp only [KerD45Data.A0sh,KerD45Data.A1sh,KerD45Data.Bsh,shifted,Fin.val_one]
    have hz1 := CharTwo.add_self_eq_zero (C y*p*D.Bj 1)
    have hz2 := CharTwo.add_self_eq_zero (C x*c*D.Bj 1)
    linear_combination h1+hz1+hz2
  · simp only [KerD45Data.A0sh,KerD45Data.A1sh,KerD45Data.Bsh,shifted,Fin.val_two]
    have hz1 := CharTwo.add_self_eq_zero (C y*p*D.Bj 2)
    have hz2 := CharTwo.add_self_eq_zero (C x*c*D.Bj 2)
    linear_combination h2+hz1+hz2






end ProximityPrize.SubmissionBinaryLower.B6407OffPlaneTangent

end Merged_OffPlaneTangent6407

-- merged module OffPlaneSeedTangent6407
section Merged_OffPlaneSeedTangent6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407OffPlaneTangent

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401ContactKerD B6401QuotInterp B6401KerDOrders B6407Table4Common B6407Table4Common.KerD45Data
open B6407Prefix
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

/-- The ordinary degree-m initial form evaluated in the chart with spatial
coordinate one. Its coefficients can live in the seed polynomial ring. -/
noncomputable def initial {R : Type*} [CommRing R] (P : BiPoly R) (m : ℕ) : R[X] :=
  ∑ j∈Finset.range (m+1),monomial j ((P.coeff j).coeff (m-j))

theorem initial_coeff {R : Type*} [CommRing R] (P : BiPoly R) (m j : ℕ) :
    (initial P m).coeff j=if j≤ m then (P.coeff j).coeff (m-j) else 0 := by
  classical
  rw [initial,finsetSum_coeff]
  by_cases hj : j≤ m
  · rw [if_pos hj,Finset.sum_eq_single j]
    · simp
    · intro t ht ne
      simp [coeff_monomial,ne]
    · intro out
      exact (out (Finset.mem_range.mpr (by omega))).elim
  · rw [if_neg hj]
    apply Finset.sum_eq_zero
    intro t ht
    have h := Finset.mem_range.mp ht
    simp [coeff_monomial,show t≠j by omega]

theorem initial_degree {R : Type*} [CommRing R] (P : BiPoly R) (m : ℕ) :
    (initial P m).natDegree≤ m := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [initial_coeff,if_neg (by omega)]









open P64LineOrder B6402MixedDegree
open B6401ListAndMCA (evalZBiPoly)

theorem seed_line_shift {L : Type*} [Field L]
    (P : BiPoly (Polynomial L)) (x : L) (y : L[X]) (z : L) :
    evalZBiPoly (lineShift P x y) z=shiftBi x (y.eval z) (evalZBiPoly P z) := by
  let e := evalRingHom z
  let f := Polynomial.mapRingHom e
  have hx : f.comp (compRingHom ((X:Polynomial (Polynomial L))+C (C x)))=
      (compRingHom (C x+X)).comp f := by
    apply RingHom.ext
    intro Q
    change (Q.comp ((X:Polynomial (Polynomial L))+C (C x))).map e=
      (Q.map e).comp (C x+X)
    simp [Polynomial.map_comp,Polynomial.map_add,Polynomial.map_X,Polynomial.map_C,e,add_comm]
  change ((P.comp (X+C (C y))).map (compRingHom (X+C (C x)))).map f=
    ((P.map f).map (compRingHom (C x+X))).comp (C (C (y.eval z))+X)
  rw [Polynomial.map_map,hx,←Polynomial.map_map]
  simp only [Polynomial.map_comp,Polynomial.map_add,Polynomial.map_X,Polynomial.map_C,
    Polynomial.coe_mapRingHom,e,Polynomial.coe_evalRingHom,eval_C]
  rw [add_comm (X:BiPoly L)]
  simp [f,e,coe_compRingHom,C_comp]






open B6402HardFactor
open B6407HybridP64 (linePow eval_linePow)



end ProximityPrize.SubmissionBinaryLower.B6407OffPlaneTangent

end Merged_OffPlaneSeedTangent6407

-- merged module TangentInterpolation6407
section Merged_TangentInterpolation6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407TangentInterpolation

open Polynomial B6401ContactKerD B6407GradedTailSource B6407GradedTailInterpolation
open B6407GradedTailBox B6407OffPlaneTangent BCHKSSubstitutionVanish
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 5500
set_option Elab.async false
local notation (priority := high) "X" => Polynomial.X

def ordinaryCost (m q T : ℕ) : ℕ :=
  ∑ j : Fin m,(m-j.val)*(T-q*j.val+1)

def markedCost (m T : ℕ) : ℕ :=
  ∑ k : Fin m,(k.val+1)*(T+1)

def multiplierGain (m r T H : ℕ) : ℕ :=
  ∑ k : Fin m,if r*(m-k.val)≤ k.val then
    (k.val-r*(m-k.val)+1)*(T-H*(m-k.val)+1) else 0

private theorem filtered_sum {ι : Type*} [Fintype ι] (p : ι→ Prop) [DecidablePred p]
    (f : ι→ℕ) : (∑ i : {i // p i},f i.val)=∑ i : ι,if p i then f i else 0 := by
  let e := Equiv.sumCompl p
  have h := Fintype.sum_equiv e (fun s => Sum.elim (fun i : {i // p i} => f i.val)
    (fun _ : {i // ¬p i} => 0) s) (fun i => if p i then f i else 0) (by
      intro s
      cases s with
      | inl i => simp [e,Equiv.sumCompl_apply_inl,i.property]
      | inr i => simp [e,Equiv.sumCompl_apply_inr,i.property])
  simpa only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.sum_const_zero,add_zero] using h

private theorem count_split {ι : Type*} [Fintype ι] (p : ι→ Prop) [DecidablePred p]
    (f : ι→ℕ) :
    (∑ i : {i // ¬p i},f i.val)+(∑ i : {i // p i},f i.val)=∑ i,f i := by
  rw [filtered_sum,filtered_sum,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by by_cases h : p i <;> simp [h]

variable {K : Type*} [Field K] [CharP K 2]

private noncomputable def initialLM (m : ℕ) : BiPoly (Polynomial K)→ₗ[K]Polynomial K[X] where
  toFun := fun p => initial p m
  map_add' a b := by
    simp only [initial,coeff_add,map_add,Finset.sum_add_distrib]
  map_smul' a b := by
    simp only [initial,Polynomial.coeff_smul,smul_monomial,Finset.smul_sum,RingHom.id_apply]

private theorem jet_box {w q W T d : ℕ} (v : Columns w q W T d→ K)
    (x : K) (y : K[X]) (hy : y.natDegree≤ q) (seed : q*d≤ T) (k : ℕ) :
    InBox (initial (P64LineOrder.lineShift (poly v) x y) k) k T := by
  refine ⟨initial_degree _ _,?_⟩
  intro j
  rw [initial_coeff]
  split_ifs
  · exact (shifted_seed_cap v x y hy seed j (k-j)).trans (Nat.sub_le _ _)
  · simp

private theorem boxed_ext {D H : ℕ} {P Q : Polynomial K[X]}
    (p : InBox P D H) (q : InBox Q D H)
    (same : ∀ j : Fin (D+1),∀ a : Fin (H+1),(P.coeff j.val).coeff a.val=(Q.coeff j.val).coeff a.val) :
    P=Q := by
  apply Polynomial.ext
  intro j
  by_cases high : D< j
  · rw [coeff_eq_zero_of_natDegree_lt (p.1.trans_lt high),coeff_eq_zero_of_natDegree_lt (q.1.trans_lt high)]
  apply Polynomial.ext
  intro a
  by_cases h : H< a
  · rw [coeff_eq_zero_of_natDegree_lt ((p.2 j).trans_lt h),coeff_eq_zero_of_natDegree_lt ((q.2 j).trans_lt h)]
  exact same ⟨j,by omega⟩ ⟨a,by omega⟩

/-- Every jet below the marked site's ordinary order is inactive. -/
theorem inactive_below_marked_order (m r k : ℕ) (lt : k< m-m/(r+1)) :
    ¬r*(m-k)≤ k := by
  intro le
  have km : k≤ m := (lt.trans_le (Nat.sub_le _ _)).le
  have step : (m-k)*(r+1)≤ m := by
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm (m-k) r]
    exact (Nat.add_le_add_right le _).trans_eq (Nat.add_sub_of_le km)
  have div : m-k≤ m/(r+1) := (Nat.le_div_iff_mul_le (Nat.succ_pos r)).mpr step
  omega

/-- The ordinary equations are imposed on unmarked points. At each marked
point every tangent jet below order m is a multiple of the required power. -/
theorem interpolate_with_marked_order {I : Type*} [Fintype I] [DecidableEq I] {w q W T d m r H : ℕ}
    (x : I→ K) (y : I→ K[X]) (hy : ∀ i,(y i).natDegree≤ q)
    (E : Finset I) (tangent : I→ Polynomial K[X])
    (nonzero : ∀ i∈E,tangent i≠0) (bounded : ∀ i∈E,InBox (tangent i) r H)
    (span : w*d≤ W) (seed : q*d≤ T) (height : H*m≤ T)
    (fee : Fintype.card {i : I // i∉E}*ordinaryCost m q T+E.card*markedCost m T <
      Fintype.card (Columns w q W T d)+E.card*multiplierGain m r T H) :
    ∃ G : BiPoly (Polynomial K),G≠0 ∧ G.natDegree≤ d ∧
      (∀ j i,((G.coeff j).coeff i).natDegree≤ T) ∧
      (∀ z (P : K[X]),P.natDegree≤ w → (triEval G z P).natDegree≤ W) ∧
      (∀ i∉E,P64LineOrder.OrdGE G (x i) (y i) m) ∧
      (∀ i∈E,P64LineOrder.OrdGE G (x i) (y i) (m-m/(r+1))) ∧
      ∀ i∈E,∀ k< m,(tangent i)^(m-k)∣initial (P64LineOrder.lineShift G (x i) (y i)) k := by
  classical
  let C₀ := Columns w q W T d
  let good := {i : I // i∉E}
  let active (k : Fin m) := r*(m-k.val)≤ k.val
  let low := {k : Fin m // ¬active k}
  let high := {k : Fin m // active k}
  let L := E × high
  let R₀ := OrdRows (fun _ : good => m) q T
  let R₁ := Σ ik : E × low, Box ik.2.val.val T
  let shifted (i : I) : (C₀→ K)→ₗ[K]BiPoly (Polynomial K) :=
    (P64C6Flat.lineShiftLM (x i) (y i)).comp (polyLinear w q W T d)
  let O : (C₀→ K)→ₗ[K]((R₀ ⊕ R₁)→ K) :=
    { toFun := fun v row => match row with
        | .inl ⟨i,j,k,a⟩ => (((shifted i.val v).coeff j.val).coeff k.val).coeff a.val
        | .inr ⟨ik,j,a⟩ => ((initial (shifted ik.1.val v) ik.2.val.val).coeff j.val).coeff a.val
      map_add' := fun u v => by
        funext row
        rcases row with ⟨i,j,k,a⟩|⟨ik,j,a⟩
        · simp only [map_add,coeff_add,Pi.add_apply]
        · simp only [map_add,initial,coeff_add,Finset.sum_add_distrib,Pi.add_apply]
      map_smul' := fun b v => by
        funext row
        rcases row with ⟨i,j,k,a⟩|⟨ik,j,a⟩
        · simp only [map_smul,Polynomial.coeff_smul,Pi.smul_apply,RingHom.id_apply]
        · change (((initialLM ik.2.val.val) (shifted ik.1.val (b • v))).coeff j.val).coeff a.val =
            b • (((initialLM ik.2.val.val) (shifted ik.1.val v)).coeff j.val).coeff a.val
          simp only [map_smul,Polynomial.coeff_smul,RingHom.id_apply] }
  let k (j : L) := j.2.val.val
  let d₁ (j : L) := r*(m-k j)
  let h₁ (j : L) := H*(m-k j)
  let D (j : L) := k j-d₁ j
  let ZH (j : L) := T-h₁ j
  let jet (j : L) := (initialLM (k j)).comp (shifted j.1.val)
  let tail (j : L) := (tangent j.1.val)^(m-k j)
  have dx (j : L) : D j+d₁ j=k j := Nat.sub_add_cancel j.2.property
  have hx (j : L) : ZH j+h₁ j=T :=
    Nat.sub_add_cancel ((Nat.mul_le_mul_left H (Nat.sub_le _ _)).trans height)
  have hcap (j : L) : InBox (tail j) (d₁ j) (h₁ j) := by
    simpa only [tail,d₁,h₁,mul_comm] using box_pow (bounded j.1.val j.1.property) (m-k j)
  have jcap (j : L) (v : C₀→ K) : InBox (jet j v) (D j+d₁ j) (ZH j+h₁ j) := by
    rw [dx,hx]
    exact jet_box v (x j.1.val) (y j.1.val) (hy j.1.val) seed (k j)
  have card₀ : Fintype.card R₀=Fintype.card good*ordinaryCost m q T := by
    rw [ord_row_count]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,ordinaryCost]
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (m-j)*(T-q*j+1)) m]
  have card₁ : Fintype.card R₁=E.card*(∑ j : low,(j.val.val+1)*(T+1)) := by
    simp only [R₁,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin,Fintype.sum_prod_type,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_coe]
  have cost : (∑ j : L,(D j+d₁ j+1)*(ZH j+h₁ j+1))=
      E.card*(∑ j : high,(j.val.val+1)*(T+1)) := by
    simp only [dx,hx,k,L,Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,Nat.cast_id,Fintype.card_coe]
  have gain : (∑ j : L,(D j+1)*(ZH j+1))=E.card*multiplierGain m r T H := by
    simp only [D,ZH,d₁,h₁,k,L,Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,Nat.cast_id,Fintype.card_coe,multiplierGain]
    exact congrArg (E.card*·) (filtered_sum active
      (fun j : Fin m => (j.val-r*(m-j.val)+1)*(T-H*(m-j.val)+1)))
  have sc : Fintype.card (R₀⊕R₁)+(∑ j : L,(D j+d₁ j+1)*(ZH j+h₁ j+1)) <
      Fintype.card C₀+(∑ j : L,(D j+1)*(ZH j+1)) := by
    rw [Fintype.card_sum,card₀,card₁,cost,gain,add_assoc,←Nat.mul_add,count_split active (fun j : Fin m => (j.val+1)*(T+1))]
    exact fee
  obtain ⟨u,un,oo,jj⟩ := exists_interpolant_with_tail_boxes O jet tail D ZH d₁ h₁
    (fun j => pow_ne_zero _ (nonzero _ j.1.property)) hcap jcap sc
  have low_zero (i : I) (hi : i∈E) (l : ℕ) (lm : l< m) (ac : ¬r*(m-l)≤ l) :
      initial (P64LineOrder.lineShift (poly u) (x i) (y i)) l=0 := by
    let t : Fin m := ⟨l,lm⟩
    apply boxed_ext (jet_box u (x i) (y i) (hy i) seed l) (by constructor <;> simp)
    intro j b
    have row := congrFun oo (.inr ⟨(⟨i,hi⟩,⟨t,ac⟩),j,b⟩)
    change ((initial (P64LineOrder.lineShift (poly u) (x i) (y i)) l).coeff j.val).coeff b.val=0 at row
    simpa only [coeff_zero] using row
  have zero : poly (0 : C₀→ K)=0 := (polyLinear w q W T d).map_zero
  refine ⟨poly u,fun h => un (poly_injective w q W T d (h.trans zero.symm)),poly_degree u,
    (poly_solve_degrees u span).1,?_,?_,?_,?_⟩
  · intro z P pd
    exact BCHKSSubstitutionVanish.triEval_natDegree_le_of_weighted_X_cap _ z P w W pd
      (poly_solve_degrees u span).2
  · intro i ni a j aj
    apply Polynomial.ext
    intro b
    rw [coeff_zero]
    by_cases big : T-q*j< b
    · exact coeff_eq_zero_of_natDegree_lt ((shifted_seed_cap u (x i) (y i) (hy i) seed j a).trans_lt big)
    · have jl : j< m := by omega
      have al : a< m-j := by omega
      have bl : b< T-q*j+1 := by omega
      let jdx : R₀ := ⟨⟨i,ni⟩,⟨j,jl⟩,⟨a,al⟩,⟨b,bl⟩⟩
      exact congrFun oo (.inl jdx)
  · intro i hi a j small
    have z := low_zero i hi (a+j) (small.trans_le (Nat.sub_le _ _)) (inactive_below_marked_order m r (a+j) small)
    have e := congrArg (fun p : Polynomial K[X] => p.coeff j) z
    rw [initial_coeff,if_pos (by omega : j≤ a+j),show a+j-j=a by omega,coeff_zero] at e
    exact e
  · intro i hi l lm
    let t : Fin m := ⟨l,lm⟩
    by_cases ac : active t
    · exact jj (⟨⟨i,hi⟩,⟨t,ac⟩⟩ : L)
    · rw [low_zero i hi l lm ac]
      exact dvd_zero _


/-- The ordinary equations are imposed on unmarked points. At each marked
point every tangent jet below order m is a multiple of the required power. -/
theorem interpolate {I : Type*} [Fintype I] [DecidableEq I] {w q W T d m r H : ℕ}
    (x : I→ K) (y : I→ K[X]) (hy : ∀ i,(y i).natDegree≤ q)
    (E : Finset I) (tangent : I→ Polynomial K[X])
    (nonzero : ∀ i∈E,tangent i≠0) (bounded : ∀ i∈E,InBox (tangent i) r H)
    (span : w*d≤ W) (seed : q*d≤ T) (height : H*m≤ T)
    (fee : Fintype.card {i : I // i∉E}*ordinaryCost m q T+E.card*markedCost m T <
      Fintype.card (Columns w q W T d)+E.card*multiplierGain m r T H) :
    ∃ G : BiPoly (Polynomial K),G≠0 ∧ G.natDegree≤ d ∧
      (∀ j i,((G.coeff j).coeff i).natDegree≤ T) ∧
      (∀ z (P : K[X]),P.natDegree≤ w → (triEval G z P).natDegree≤ W) ∧
      (∀ i∉E,P64LineOrder.OrdGE G (x i) (y i) m) ∧
      ∀ i∈E,∀ k< m,(tangent i)^(m-k)∣initial (P64LineOrder.lineShift G (x i) (y i)) k := by
  obtain ⟨G,ne,degree,seedCap,spatial,ordinary,_,jets⟩ :=
    interpolate_with_marked_order x y hy E tangent nonzero bounded span seed height fee
  exact ⟨G,ne,degree,seedCap,spatial,ordinary,jets⟩

end ProximityPrize.SubmissionBinaryLower.B6407TangentInterpolation

end Merged_TangentInterpolation6407

-- merged module TangentCapture6407
section Merged_TangentCapture6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407TangentInterpolation

open Polynomial B6401ContactKerD BCHKSSubstitutionVanish B6407OffPlaneTangent
open B6407GradedTailRoot (local_tail_root)
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5500
set_option Elab.async false
local notation (priority := high) "X" => Polynomial.X

private theorem swapped_eval {K : Type*} [Field K] (G : BiPoly (Polynomial K))
    (z : K) (P : K[X]) :
    (Polynomial.Bivariate.swap G).eval₂
        (eval₂RingHom (Polynomial.C.comp (evalRingHom z)) P) X = triEval G z P := by
  induction G using Polynomial.induction_on' with
  | add p q pih qih =>
    rw [map_add,eval₂_add,pih,qih]
    simp [triEval]
  | monomial j p =>
    induction p using Polynomial.induction_on' with
    | add a b ah bh =>
      rw [map_add, map_add, eval₂_add,ah,bh]
      simp [triEval]
    | monomial i a =>
      rw [Polynomial.Bivariate.swap_monomial_monomial]
      simp only [triEval,specializeZ,Polynomial.map_monomial,Polynomial.coe_mapRingHom,
        Polynomial.eval_monomial,Polynomial.eval₂_monomial,Polynomial.coe_eval₂RingHom,RingHom.comp_apply]
      rw [←C_mul_X_pow_eq_monomial]
      ac_rfl

private theorem coeff_swap {R : Type*} [CommRing R] (P : Polynomial R[X]) (a b : ℕ) :
    ((Polynomial.Bivariate.swap P).coeff a).coeff b=(P.coeff b).coeff a := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,coeff_add,hp,hq]
  | monomial j p =>
    induction p using Polynomial.induction_on' with
    | add u v hu hv => simp only [map_add,coeff_add,hu,hv]
    | monomial i c =>
      rw [Polynomial.Bivariate.swap_monomial_monomial]
      simp only [coeff_monomial,Finsupp.single_apply]
      by_cases a=i <;> by_cases b=j <;> simp [*,eq_comm]


private noncomputable def spatialBlow {K : Type*} [Field K]
    (G : BiPoly (Polynomial K)) : BiPoly (Polynomial K) :=
  G.comp (C (X : Polynomial K[X])*X)

private theorem coeff_spatialBlow {K : Type*} [Field K] (G : BiPoly (Polynomial K)) (j : ℕ) :
    (spatialBlow G).coeff j=X^j*G.coeff j := by
  unfold spatialBlow
  rw [comp_C_mul_X_coeff,mul_comm]

private theorem initial_jet {K : Type*} [Field K] (G : BiPoly (Polynomial K)) (n : ℕ) :
    (Polynomial.Bivariate.swap (spatialBlow G)).coeff n=initial G n := by
  apply Polynomial.ext
  intro j
  rw [coeff_swap,coeff_spatialBlow,coeff_X_pow_mul',initial_coeff]

private theorem evaluate_blow {K : Type*} [Field K] (G : BiPoly (Polynomial K)) (z : K) (V : K[X]) :
    triEval (spatialBlow G) z V=triEval G z (X*V) := by
  simp only [triEval,specializeZ,spatialBlow,Polynomial.map_comp,Polynomial.map_mul,Polynomial.map_C,
    Polynomial.map_X,Polynomial.coe_mapRingHom,eval_comp,eval_mul,eval_C,eval_X]

theorem tangent_fit_root {K : Type*} [Field K] (G : BiPoly (Polynomial K)) (x z : K)
    (y P : K[X]) (g : Polynomial K[X]) (m : ℕ)
    (fit : P.eval x=y.eval z)
    (root : (g.map (evalRingHom z)).eval ((taylor x P).coeff 1)=0)
    (jets : ∀ k< m,g^(m-k)∣initial (P64LineOrder.lineShift G x y) k) :
    (X-C x)^m∣triEval G z P := by
  have candidate : (taylor x P-C (y.eval z)).eval 0=0 := by simp [taylor_eval,fit]
  obtain ⟨V,eV⟩ := X_dvd_iff.mpr (by simpa only [coeff_zero_eq_eval_zero] using candidate)
  have v : V.eval 0=(taylor x P).coeff 1 := by
    have t := congrArg (fun p : K[X] => p.coeff 1) eV
    rw [coeff_sub,coeff_C,if_neg (by decide : (1:ℕ)≠0),sub_zero] at t
    have eq : (X*V).coeff 1=V.coeff 0 := by simpa only [Nat.zero_add] using coeff_X_mul V 0
    rwa [eq,coeff_zero_eq_eval_zero,eq_comm] at t
  let phi : Polynomial K[X]→+*K[X] := eval₂RingHom (Polynomial.C.comp (evalRingHom z)) V
  have rt : (X : K[X])∣phi g := by
    apply Polynomial.X_dvd_iff.mpr
    have ep : phi g=((g.map (evalRingHom z)).map Polynomial.C).eval V := by
      dsimp only [phi]
      rw [Polynomial.coe_eval₂RingHom,eval₂_eq_eval_map,map_map]
    rw [ep,coeff_zero_eq_eval_zero]
    have ev := Polynomial.eval_map_apply (p:=(g.map (evalRingHom z)).map
      (Polynomial.C : K→+*K[X])) (evalRingHom (0:K)) V
    have mm : (((g.map (evalRingHom z)).map (Polynomial.C : K→+*K[X])).map (evalRingHom 0)) =
        (g.map (evalRingHom z)) := by
      have e : (evalRingHom (0:K)).comp (Polynomial.C : K→+*K[X])=RingHom.id K := by ext a; simp
      rw [map_map,e,Polynomial.map_id]
    rw [mm,Polynomial.coe_evalRingHom] at ev
    rw [←ev,v]
    exact root
  let Q := P64LineOrder.lineShift G x y
  have jet (k : ℕ) (km : k< m) : g^(m-k)∣(Polynomial.Bivariate.swap (spatialBlow Q)).coeff k := by
    rw [initial_jet]
    exact jets k km
  have h := local_tail_root (Polynomial.Bivariate.swap (spatialBlow Q)) phi X g m rt jet
  change (X:K[X])^m∣(Polynomial.Bivariate.swap (spatialBlow Q)).eval₂
    (eval₂RingHom (Polynomial.C.comp (evalRingHom z)) V) X at h
  rw [swapped_eval,evaluate_blow] at h
  have eq := specializeZ_shift G (C x) y z
  rw [eval_C] at eq
  have comp_eq := comp_eval_eq_shift_eval_tail (specializeZ G z) P x (y.eval z)
  rw [←eq] at comp_eq
  have comp : (triEval G z P).comp (X+C x)=triEval Q z (X*V) := by
    rw [←eV,taylor_apply]
    exact comp_eq
  rw [←comp] at h
  let psi : K[X]→+*K[X] := compRingHom (X-C x)
  have hd := _root_.map_dvd psi h
  change (X^m).comp (X-C x)∣((triEval G z P).comp (X+C x)).comp (X-C x) at hd
  simpa only [pow_comp,X_comp,comp_assoc,add_comp,C_comp,sub_add_cancel,comp_X] using hd

/-- Fit sites contribute order m in either chart. The strict fit load then
forces the ordinary interpolation equation on the original graph. -/
theorem capture {K I : Type*} [Field K] (x : I↪K) (y : I→ K[X])
    (G : BiPoly (Polynomial K)) (z : K) (P : K[X]) (m W : ℕ) (fit E : Finset I)
    (g : I→ Polynomial K[X])
    (agree : ∀ i∈fit,P.eval (x i)=(y i).eval z)
    (ord : ∀ i∉E,P64LineOrder.OrdGE G (x i) (y i) m)
    (jets : ∀ i∈E,∀ k< m,(g i)^(m-k)∣initial (P64LineOrder.lineShift G (x i) (y i)) k)
    (tan : ∀ i∈E,i∈fit → ((g i).map (evalRingHom z)).eval ((taylor (x i) P).coeff 1)=0)
    (degree : (triEval G z P).natDegree≤ W) (load : W< m*fit.card) :
    triEval G z P=0 := by
  classical
  by_contra ne
  have div (i : I) (hi : i∈fit) : (X-C (x i))^m∣triEval G z P := by
    by_cases mark : i∈E
    · exact tangent_fit_root G (x i) z (y i) P (g i) m (agree i hi) (tan i mark hi) (jets i mark)
    · exact (le_rootMultiplicity_iff ne).mp
        (P64LineOrder.le_rootMultiplicity_triEval G (x i) z (y i) P m
          (ord i mark) (agree i hi) ne)
  have cap := (B6407Table4Common.sum_ord_le_natDegree_of_dvd fit x x.injective
    (triEval G z P) ne (fun _ => m) div).trans degree
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at cap
  exact (Nat.not_le_of_lt load) (by simpa only [Nat.mul_comm m] using cap)

end ProximityPrize.SubmissionBinaryLower.B6407TangentInterpolation

end Merged_TangentCapture6407
end UnitOfTangentCapture6407

-- Source unit TangentGenericSupply6407.lean
section UnitOfTangentGenericSupply6407
set_option Elab.async false

-- merged module TangentLabels6407
section Merged_TangentLabels6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407TangentInterpolation

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6402MixedDegree
open B6407Table4Common B6407OffPlaneTangent
open B6407HybridP64 (A BadOn6407 linePow eval_linePow)
open B6407GradedTailBox (InBox)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 5500
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X





end ProximityPrize.SubmissionBinaryLower.B6407TangentInterpolation

end Merged_TangentLabels6407

-- merged module TangentGenericSupply6407
section Merged_TangentGenericSupply6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407TangentInterpolation

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6402MixedDegree B6402PrimarySystem
open B6407Table4Common B6401ResLineOrd B6402LocalInput
open B6407HybridP64 (A BadOn6407 linePow eval_linePow)
open B6401ListAndMCA (evalZBiPoly)
open B6401PointSurplus (evalZContact_sum_kerD resY_f0_f1_ne_zero_of_irred_deg1)
open B6401FactorBound (PjZ CjZ BjZ resultant_54_ne_zero card_evalZBiPoly_natDegree_lt_le
  card_evalZ_poly_eq_zero_le degZ_resultant_biPoly_le)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 5500
set_option Elab.async false
local notation "Fld" => BinaryIRSProfile.Field
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

lemma map_PjZ {W_F : ℕ} (f_coord : KerDIdx wY W_F 1 → Polynomial Fld) (j : Fin 3) (z : Fld)
    (D : KerD45Data) (hWF : D.W_F = W_F)
    (hfc : ∀ e : KerDIdx wY W_F 1, (f_coord e).eval z = D.f_coord ⟨e.1, hWF ▸ e.2⟩) :
    (PjZ f_coord j).map (Polynomial.evalRingHom z) = D.Pj j := by
  subst hWF
  unfold PjZ KerD45Data.Pj
  rw [Polynomial.map_sum]
  apply Finset.sum_congr rfl; intro e _
  split_ifs
  · rw [Polynomial.map_monomial, Polynomial.coe_evalRingHom, hfc e]
  · rw [Polynomial.map_zero]

lemma map_CjZ {W_F : ℕ} (f_coord : KerDIdx wY W_F 1 → Polynomial Fld) (j : Fin 3) (z : Fld)
    (D : KerD45Data) (hWF : D.W_F = W_F)
    (hfc : ∀ e : KerDIdx wY W_F 1, (f_coord e).eval z = D.f_coord ⟨e.1, hWF ▸ e.2⟩) :
    (CjZ f_coord j).map (Polynomial.evalRingHom z) = D.Cj j := by
  subst hWF
  unfold CjZ KerD45Data.Cj
  rw [Polynomial.map_sum]
  apply Finset.sum_congr rfl; intro e _
  split_ifs
  · rw [Polynomial.map_monomial, Polynomial.coe_evalRingHom, hfc e]
  · rw [Polynomial.map_zero]

lemma map_BjZ {W_F : ℕ} (f_coord : KerDIdx wY W_F 1 → Polynomial Fld) (j : Fin 3) (z : Fld)
    (D : KerD45Data) (hWF : D.W_F = W_F)
    (hfc : ∀ e : KerDIdx wY W_F 1, (f_coord e).eval z = D.f_coord ⟨e.1, hWF ▸ e.2⟩) :
    (BjZ f_coord j).map (Polynomial.evalRingHom z) = D.Bj j := by
  subst hWF
  unfold BjZ KerD45Data.Bj
  rw [Polynomial.map_sum]
  apply Finset.sum_congr rfl; intro e _
  split_ifs
  · rw [Polynomial.map_monomial, Polynomial.coe_evalRingHom, hfc e]
  · rw [Polynomial.map_zero]



noncomputable def pivot {u₀ u₁ : I→ K} {q : ℕ} (f : Model u₀ u₁ q)
    (i : I) (a b j : ℕ) : K[X] :=
  (twCoeff (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc) a b).coeff j

theorem pivot_exists {u₀ u₁ : I→ K} {q : ℕ} (f : Model u₀ u₁ q) :
    ∃ a b j : I→ℕ,∀ i,a i+b i=f.k i ∧ pivot f i (a i) (b i) (j i)≠0 := by
  have each (i : I) : ∃ a b j,a+b=f.k i ∧ pivot f i a b j≠0 := by
    obtain ⟨a,b,sum,ne⟩ := f.exactOrd i
    by_contra! no
    apply ne
    apply Polynomial.ext
    intro j
    exact (no a b j sum).trans (coeff_zero _).symm
  choose a b j h using each
  exact ⟨a,b,j,h⟩

theorem pivot_degree {u₀ u₁ : I→ K} {q H : ℕ} (f : Model u₀ u₁ q) (hf : mixed q f.F≤ H)
    (i : I) (a b j : ℕ) : (pivot f i a b j).natDegree≤ H := by
  unfold pivot twCoeff
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_contra nz
  have cap := factor_series (by decide : 0< wY) (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)
    (B6407HybridP64.linePow_natDegree_le u₀ u₁ q i) f.fc f.F f.eq hf f.degree a
  have goal := cap.seed j b n nz
  simp only [zero_mul,zero_add,one_mul] at goal
  omega


end ProximityPrize.SubmissionBinaryLower.B6407TangentInterpolation

end Merged_TangentGenericSupply6407
end UnitOfTangentGenericSupply6407

-- Source unit NativeLabelAssembly6407.lean
section UnitOfNativeLabelAssembly6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6407Table4Common
open B6402HardFactor B6402MixedDegree B6402PrimarySystem B6402LocalInput P64LineOrder
open B6407HybridP64 (A linePow BadOn6407)
open B6401ListAndMCA (evalZBiPoly)
open B6401PointSurplus (evalZContact_sum_kerD resY_f0_f1_ne_zero_of_irred_deg1)
open B6401FactorBound (G_val resultant_54_ne_zero card_evalZBiPoly_natDegree_lt_le
  card_evalZ_poly_eq_zero_le degZ_resultant_biPoly_le)
open B6407LabelFibre (exceptional leading leading_ne leading_seed_cap order_three_fits order_three_exceptional)
open B6407TangentInterpolation (pivot pivot_exists pivot_degree)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 5600
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

/-- Native inputs for one actual retained witness. The profile, fit set, and
specialization are fixed by the generic factor and the chosen label. -/
structure NativeAt {u₀ u₁ : I→ K} {q : ℕ} (f : Model u₀ u₁ q)
    (z : K) (P : K[X]) (Az : Finset I) where
  D : KerD45Data
  weight : D.W_F=f.WF
  orders : D.k=f.k
  received : ∀ i,D.y i=u₀ i+z^q*u₁ i
  contact : D.F=evalZContact f.F z
  coord : ∀ e : KerDIdx wY f.WF 1,
    (f.fc e).eval z=D.f_coord ⟨e.val,by rw [weight]; exact e.property⟩
  message : D.P=P
  fitSet : D.Az=Az
  exactOrder : ∀ i,¬twOrdGE
    (∑ e,locC (D.f_coord e)*kerDLocalPoly (BinaryIRSProfile.domain i) (D.y i) e.val) (D.k i+1)
  slopeFibre : ∀ i,D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0 ↔ exceptional f i
  primitiveFibre : ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
    D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0
  oddStable : ∀ i j, j=3 ∨ j=5 →
    ((D.f0.map (evalRingHom (BinaryIRSProfile.domain i))).coeff j=0 ↔
      (evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff j=0)
  oddStable4 : ∀ i, ((D.f0.map (evalRingHom (BinaryIRSProfile.domain i))).coeff 4=0 ↔
      (evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 4=0)
  forcedFits : ∀ i,D.k i=3 → i∈D.Az
  fullFits : ∀ i,i∈D.Az ↔ D.P.eval (BinaryIRSProfile.domain i)=D.y i

private theorem fibre_swap {F : Type*} [Field F] (g : BiPoly (Polynomial F)) (x z : F) :
    (evalXAt g x).map (evalRingHom z)=(evalZBiPoly g z).map (evalRingHom x) := by
  apply Polynomial.ext_iff.mpr
  intro j
  simpa only [evalXAt,evalZBiPoly,Polynomial.coeff_map,Polynomial.coe_mapRingHom,
    Polynomial.coe_evalRingHom,eval_C] using
    (Polynomial.eval_map_apply (p:=g.coeff j) (evalRingHom z) (C x)).symm

private theorem odd_seed_cap {u₀ u₁ : I→ K} {q H : ℕ} (f : Model u₀ u₁ q)
    (height : mixed q f.F≤ H) (x : K) (j : ℕ) :
    ((evalXAt (f.F.coeff 0) x).coeff j).natDegree≤ H := by
  let g := evalXAt (f.F.coeff 0) x
  let b := (f.F.coeff 0).coeff j
  change (g.coeff j).natDegree≤ H
  rw [show g.coeff j=Polynomial.eval (C x) b by
    unfold g at ⊢
    simp only [evalXAt,coeff_map,Polynomial.coe_evalRingHom]
    rfl]
  rw [b.eval_eq_sum_range' (Nat.lt_succ_self b.natDegree)]
  apply natDegree_sum_le_of_forall_le
  intro k _
  apply natDegree_mul_le.trans
  have hp : ((C x : K[X])^k).natDegree=0 := by rw [←map_pow,natDegree_C]
  rw [hp,add_zero]
  by_cases n : b.coeff k=0
  · simp [n]
  exact ((mixed_le_iff q H f.F).mp height 0 j k n).trans' (Nat.le_add_right _ _)

private theorem slope_seed_cap {u₀ u₁ : I→ K} {q H : ℕ} (f : Model u₀ u₁ q)
    (height : mixed q f.F≤ H) (x : K) :
    (evalXAt (f.F.coeff 1) x).leadingCoeff.natDegree≤ H := by
  let g := evalXAt (f.F.coeff 1) x
  let b := (f.F.coeff 1).coeff g.natDegree
  change g.leadingCoeff.natDegree≤ H
  rw [←coeff_natDegree,show g.coeff g.natDegree=Polynomial.eval (C x) b by
    unfold g at ⊢
    simp only [evalXAt,coeff_map,Polynomial.coe_evalRingHom]
    rfl]
  rw [b.eval_eq_sum_range' (Nat.lt_succ_self b.natDegree)]
  apply natDegree_sum_le_of_forall_le
  intro j _
  apply natDegree_mul_le.trans
  have hp : ((C x : K[X])^j).natDegree=0 := by rw [←map_pow,natDegree_C]
  rw [hp,add_zero]
  by_cases n : b.coeff j=0
  · simp [n]
  exact ((mixed_le_iff q H f.F).mp height 1 g.natDegree j n).trans' (Nat.le_add_right _ _)

private theorem nonzero_mapped_of_coeff {p : K[X][X]} {z : K}
    (live : p.leadingCoeff.eval z≠0) : p.map (evalRingHom z)≠0 := by
  intro hz
  have h := congrArg (fun a : K[X] => a.coeff p.natDegree) hz
  rw [coeff_map,coeff_zero,Polynomial.coe_evalRingHom,coeff_natDegree] at h
  exact live h

private theorem roots_union_count (p : I→ K[X]) (q : ℕ)
    (h : ∀ i,(p i).natDegree≤42*q) :
    (Finset.univ.biUnion fun i => (p i).roots.toFinset).card≤2097152*(42*q) := by
  classical
  calc
    _ ≤ ∑ i : I,(p i).roots.toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _i : I,42*q := by
      apply Finset.sum_le_sum
      intro i _
      exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (h i))
    _ = _ := by simp [BinaryIRSProfile.card_index,nsmul_eq_mul]

private theorem exact_local_of_pivot {u₀ u₁ : I→ K} {q : ℕ} (f : Model u₀ u₁ q)
    (lo : 5242874≤ f.WF) (hi : f.WF≤5872020)
    (z : K) (P : K[X]) (Az : Finset I)
    (pd : P.natDegree≤ wY) (pa : A≤ Az.card)
    (fit : ∀ i∈Az,P.eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (van : evalContact (evalZContact f.F z) P=0)
    (quart : (evalZBiPoly (f.F.coeff 1) z).natDegree=4)
    (res : resultant (evalZBiPoly (f.F.coeff 0) z) (evalZBiPoly (f.F.coeff 1) z) 5 4≠0)
    (i : I) (j₁ j₂ j₃ : ℕ) (tot : j₁+j₂=f.k i) (pivotLive : (pivot f i j₁ j₂ j₃).eval z≠0) :
    let D := (B6407ZeroMiddle.retained_data f lo hi z P Az pd pa fit van quart res).val
    ¬twOrdGE (∑ e,locC (D.f_coord e)*kerDLocalPoly
      (BinaryIRSProfile.domain i) (D.y i) e.val) (D.k i+1) := by
  let D := (B6407ZeroMiddle.retained_data f lo hi z P Az pd pa fit van quart res).val
  have kd : D.k i=f.k i := rfl
  have evalLocal :
      evalZLocal (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc) z=
        ∑ e,locC (D.f_coord e)*kerDLocalPoly (BinaryIRSProfile.domain i) (D.y i) e.val := by
    unfold localized
    rw [show (∑ e,locC (D.f_coord e)*kerDLocalPoly (BinaryIRSProfile.domain i) (D.y i) e.val)=
        ∑ e : KerDIdx wY f.WF 1,locC ((f.fc e).eval z)*
          kerDLocalPoly (BinaryIRSProfile.domain i) (u₀ i+z^q*u₁ i) e.val from rfl]
    unfold evalZLocal
    rw [Polynomial.map_sum]
    apply Finset.sum_congr rfl
    intro e _
    change evalZLocal (locC (f.fc e)*kerDLocalPoly (C (BinaryIRSProfile.domain i)) (linePow u₀ u₁ q i) e.val) z=_
    rw [evalZLocal_mul,evalZLocal_locC,
      evalZLocal_kerDLocalPoly,B6407HybridP64.eval_linePow]
  have ep := congrArg (fun Q : LocalPoly K => (twCoeff Q j₁ j₂).coeff j₃) evalLocal
  have px :
      (pivot f i j₁ j₂ j₃).eval z=
        (twCoeff (∑ e,locC (D.f_coord e)*kerDLocalPoly (BinaryIRSProfile.domain i) (D.y i) e.val)
          j₁ j₂).coeff j₃ := by
    simpa only [evalZLocal,twCoeff,pivot,coeff_map,Polynomial.coe_mapRingHom,Polynomial.coe_evalRingHom] using ep
  change ¬twOrdGE _ (D.k i+1)
  intro o
  apply pivotLive
  rw [px,o j₁ j₂ (by rw [kd,←tot]; omega),coeff_zero]

private theorem live_of_no_union_root {F J : Type*} [Field F] [Fintype J] [DecidableEq F]
    (p : J→ F[X]) (z : F) (out : z∉Finset.univ.biUnion (fun i => (p i).roots.toFinset))
    (i : J) (pn : p i≠0) : (p i).eval z≠0 := by
  classical
  intro e
  exact out (Finset.mem_biUnion.mpr
    ⟨i,Finset.mem_univ _,Multiset.mem_toFinset.mpr ((mem_roots pn).mpr e)⟩)

private theorem avoid_four {F : Type*} [DecidableEq F] (z : F) (A B C D : Finset F)
    (h : z∉(A∪B)∪(C∪D)) : z∉A ∧ z∉B ∧ z∉C ∧ z∉D := by
  simpa [not_or] using h

/-- Simultaneous seed exclusions for the quartic, resultant, local pivots,
and the surviving generic fibre coefficient at each original site. -/
theorem retained_supply {u₀ u₁ : I→ K} {q : ℕ} (hq : q=1 ∨ q=2) (f : Model u₀ u₁ q)
    (lo : 5242874≤ f.WF) (hi : f.WF≤5872020) (seed : wYZ q f.F≤1902) (ht : mixed q f.F≤42*q)
    (S : Finset K) (P : K→ K[X]) (Az : K→ Finset I)
    (pd : ∀ z∈S,(P z).natDegree≤ wY)
    (van : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (pa : ∀ z∈S,A≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i) :
    ∃ E : Finset K,E.card≤500000000*q ∧ ∀ z∈S\E, Nonempty (NativeAt f z (P z) (Az z)) := by
  classical
  obtain ⟨a,b,j,piv⟩ := pivot_exists f
  let α (i : I) := pivot f i (a i) (b i) (j i)
  let β (i : I) := if exceptional f i then leading f i
    else (evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)).leadingCoeff
  have βne (i : I) : β i≠0 := by
    unfold β
    split_ifs with h
    · exact leading_ne f i h
    · exact leadingCoeff_ne_zero.mpr h
  have βcap (i : I) : (β i).natDegree≤42*q := by
    unfold β
    split_ifs
    · exact leading_seed_cap f ht i
    · exact slope_seed_cap f ht _
  let B₀ := Finset.univ.biUnion fun i => (α i).roots.toFinset
  let B₁ := Finset.univ.biUnion fun i => (β i).roots.toFinset
  have c₀ : B₀.card≤2097152*(42*q) := roots_union_count α q (fun i => pivot_degree f ht i _ _ _)
  have c₁ : B₁.card≤2097152*(42*q) := roots_union_count β q βcap
  let f₀ := f.F.coeff 0
  let f₁ := f.F.coeff 1
  have ne : f₁≠0 := by
    change f.F.coeff 1≠0
    rw [←f.slope,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr f.irreducible.ne_zero
  obtain ⟨_,_,rel⟩ := resY_f0_f1_ne_zero_of_irred_deg1 f.F f.lifted f.slope (by rw [f.quartic]; decide)
  rw [f.quartic] at rel
  let R := resultant f₀ f₁ 5 4
  have Rn : R≠0 := resultant_54_ne_zero (f.degree 0) f.quartic ne rel
  have h0 : ∀ j a,((f₀.coeff j).coeff a).natDegree≤1902 := fun j a => natDegree_Z_le_of_wYZ seed 0 j a
  have h1 : ∀ j a,((f₁.coeff j).coeff a).natDegree≤1902 := fun j a => natDegree_Z_le_of_wYZ seed 1 j a
  let B₂ := S.filter fun z => (evalZBiPoly f₁ z).natDegree≠4
  let B₃ := S.filter fun z => R.map (evalRingHom z)=0
  have c₂ : B₂.card≤1902 := by
    simpa only [B₂,show f₁.natDegree=4 from f.quartic] using card_evalZBiPoly_natDegree_lt_le f₁ ne h1 S
  have c₃ : B₃.card≤9*1902 := card_evalZ_poly_eq_zero_le R Rn
    (degZ_resultant_biPoly_le f₀ f₁ 5 4 1902 h0 h1) S
  let test (j : ℕ) (i : I) := (evalXAt f₀ (BinaryIRSProfile.domain i)).coeff j
  let forbid (j : ℕ) := Finset.univ.biUnion fun i => (test j i).roots.toFinset
  have size (j : ℕ) : (forbid j).card≤2097152*(42*q) :=
    roots_union_count (test j) q (fun i => odd_seed_cap f ht _ _)
  let main := (B₀∪B₁)∪(B₂∪B₃)
  let E := main∪((forbid 3∪forbid 5)∪forbid 4)
  refine ⟨E,?_,?_⟩
  · have e := (Finset.card_union_le (B₀∪B₁) (B₂∪B₃)).trans
      (Nat.add_le_add (Finset.card_union_le B₀ B₁) (Finset.card_union_le B₂ B₃))
    change main.card≤_ at e
    have e' : E.card ≤ main.card + ((2097152*(42*q) + 2097152*(42*q)) + 2097152*(42*q)) := by
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left
        ((Finset.card_union_le _ _).trans (Nat.add_le_add
          ((Finset.card_union_le _ _).trans (Nat.add_le_add (size 3) (size 5))) (size 4))) _)
    omega
  intro z hz
  have mem := (Finset.mem_sdiff.mp hz).1
  have outside : z ∉ main∪((forbid 3∪forbid 5)∪forbid 4) := (Finset.mem_sdiff.mp hz).2
  simp only [Finset.mem_union,not_or] at outside
  have out := outside.1
  have no (j : ℕ) (hj : j=3 ∨ j=5) : z ∉ forbid j := by
    rcases hj with rfl|rfl
    · exact outside.2.1.1
    · exact outside.2.1.2
  obtain ⟨out₀,out₁,out₂,out₃⟩ := avoid_four z B₀ B₁ B₂ B₃ out
  have live₀ (i : I) : (α i).eval z≠0 := live_of_no_union_root α z out₀ i (piv i).2
  have live₁ (i : I) : (β i).eval z≠0 := live_of_no_union_root β z out₁ i (βne i)
  have quart : (evalZBiPoly f₁ z).natDegree=4 := by
    by_contra h
    exact out₂ (Finset.mem_filter.mpr ⟨mem,h⟩)
  have hzR : R.map (evalRingHom z)≠0 := fun e => out₃ (Finset.mem_filter.mpr ⟨mem,e⟩)
  have r : resultant (evalZBiPoly f₀ z) (evalZBiPoly f₁ z) 5 4≠0 := by
    have e := resultant_map_map f₀ f₁ 5 4 (Polynomial.mapRingHom (evalRingHom z))
    change (resultant f₀ f₁ 5 4).map (evalRingHom z)≠0 at hzR
    rw [←Polynomial.coe_mapRingHom,←e] at hzR
    simpa only [evalZBiPoly] using hzR
  let fit : ∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i :=
    fun i hi => (agree z mem i).mp hi
  let d := B6407ZeroMiddle.retained_data f lo hi z (P z) (Az z)
    (pd z mem) (pa z mem) fit (van z mem) quart r
  let D := d.val
  have eqF : D.F=evalZContact f.F z := by
    rw [f.eq,evalZContact_sum_kerD,KerD45Data.F]
    rfl
  have eq₀ : D.f0=evalZBiPoly f₀ z := by
    rw [KerD45Data.f0,eqF]
    simp only [evalZContact,evalZBiPoly,coeff_map,Polynomial.coe_mapRingHom]
    rfl
  have eq₁ : D.f1=evalZBiPoly f₁ z := d.property.2.2.1
  have slope (i : I) : D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0 ↔ exceptional f i := by
    rw [eq₁,←fibre_swap]
    constructor
    · intro z0
      by_contra h
      have l := live₁ i
      simp only [β,ite_eq_right h] at l
      exact (nonzero_mapped_of_coeff l) z0
    · intro h
      change evalXAt f₁ (BinaryIRSProfile.domain i)=0 at h
      rw [h,Polynomial.map_zero]
  refine ⟨{
    D:=D, weight:=d.property.1, orders:=d.property.2.1,
    received:=fun _ => rfl, contact:=eqF, coord:=fun _ => rfl, message:=d.property.2.2.2.1, fitSet:=d.property.2.2.2.2,
    exactOrder:=fun i => exact_local_of_pivot f lo hi z (P z) (Az z)
      (pd z mem) (pa z mem) fit (van z mem) quart r i (a i) (b i) (j i) (piv i).1 (live₀ i),
    slopeFibre:=slope,
    oddStable:=?_, oddStable4:=?_,
    primitiveFibre:=?_, forcedFits:=?_, fullFits:=fun i => agree z mem i }⟩
  · intro i
    by_cases ex : exceptional f i
    · left
      rw [eq₀,←fibre_swap]
      exact nonzero_mapped_of_coeff (by simpa only [β,ite_eq_left ex,leading,f₀] using live₁ i)
    · exact Or.inr (fun e => ex ((slope i).mp e))
  · intro i j hj
    rw [eq₀,←fibre_swap,coeff_map,Polynomial.coe_evalRingHom]
    change (test j i).eval z=0 ↔ test j i=0
    exact ⟨fun h => by
      by_contra hn
      exact live_of_no_union_root (test j) z (no j hj) i hn h,fun h => by rw [h,eval_zero]⟩
  · intro i
    rw [eq₀,←fibre_swap,coeff_map,Polynomial.coe_evalRingHom]
    change (test 4 i).eval z=0 ↔ test 4 i=0
    exact ⟨fun h => by
      by_contra hn
      exact live_of_no_union_root (test 4) z outside.2.2 i hn h,fun h => by rw [h,eval_zero]⟩
  · intro i th
    have t : f.k i=3 := by rw [←d.property.2.1]; exact th
    have be := order_three_exceptional f i t
    have lead : (leading f i).eval z≠0 := by simpa only [β,ite_eq_left be] using live₁ i
    exact (agree z mem i).mpr (order_three_fits f i t z lead (P z) (van z mem))

end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
end UnitOfNativeLabelAssembly6407

-- Source unit NativeLabelPayments6407.lean
section UnitOfNativeLabelPayments6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD BCHKSSubstitutionVanish P64LineOrder
open B6407IntFarkas P64Caps.Weighted
open B6407HybridP64 (A BadOn6407 linePow arklibBoundPowQ)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

/-- The geometric output of a price construction. Both ordinary and
line-order equations are paid by the checked native original-label bounds. -/
inductive SliceTicket (u₀ u₁ : I→ K) (q : ℕ) (S : Finset K)
    (P : K→ K[X]) (Az : K→ Finset I) (budget : ℕ) : Prop
  | ordinary (Q : BiPoly (Polynomial K)) (degree height : ℕ)
      (nonzero : Q≠0) (deg : Q.natDegree≤ degree)
      (seed : ∀ j x,((Q.coeff j).coeff x).natDegree≤ height)
      (capture : ∀ z∈S,triEval Q z (P z)=0)
      (paid : max (height:ℚ) (arklibBoundPowQ q degree height)≤ budget)
  | lineOrder (Q : BiPoly (Polynomial K)) (m degree height weight gap : ℕ)
      (witness : CapWitness)
      (check : Binary6407NativeCaps.allowance m degree weight gap q height budget witness=true)
      (nonzero : Q≠0) (deg : Q.natDegree≤ degree)
      (seed : ∀ j x,((Q.coeff j).coeff x).natDegree≤ height)
      (spatial : weightedSupportDegree Q wY≤ weight)
      (capture : ∀ z∈S,triEval Q z (P z)=0)
      (deficit : ∀ z∈S,(weightedSupportDegree Q wY:ℤ)-
        (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ))+
        (2*(m:ℤ))*((Az z).card-(A:ℤ))≤(gap:ℤ))

theorem SliceTicket.card_le {u₀ u₁ : I→ K} {q : ℕ} (hq : q=1 ∨ q=2)
    {S : Finset K} {P : K→ K[X]} {Az : K→ Finset I} {budget : ℕ}
    (t : SliceTicket u₀ u₁ q S P Az budget)
    (deg : ∀ z∈S,(P z).natDegree≤ wY)
    (many : ∀ z∈S,A≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z)) : S.card≤ budget := by
  cases t with
  | ordinary Q d T qn qd hs van paid =>
    have qp : 1≤ q := by omega
    have h := B6407HybridP64.card_le_of_biPoly_pow u₀ u₁ q qp Q d T qn qd hs S P Az
      deg van many (fun z hz i hi => (agree z hz i).mp hi) bad
    exact (Nat.cast_le (α:=ℚ)).mp (h.trans paid)
  | lineOrder Q m d T W g wit chk qn qd hs qw van dg =>
    exact (Nat.cast_le (α:=ℚ)).mp
      (B6407CapSound.priced_labels u₀ u₁ m d T W g q budget wit hq chk Q qn qw qd hs
        S P Az deg van many agree bad dg)

/-- A representative may choose one equation or several equations covering
subfamilies. The prices, including the explicit exceptions, share one budget. -/
def FamilyPayment (u₀ u₁ : I→ K) (q : ℕ) (S : Finset K)
    (P : K→ K[X]) (Az : K→ Finset I) (budget : ℕ) : Prop :=
  ∃ (E : Finset K) (n : ℕ) (parts : Fin n→ Finset K) (cost : Fin n→ℕ),
    (∀ i,parts i⊆S) ∧ S⊆E∪Finset.univ.biUnion parts ∧
      (∀ i,SliceTicket u₀ u₁ q (parts i) P Az (cost i)) ∧ E.card+(∑ i,cost i)≤ budget

theorem card_le_of_family_payment {u₀ u₁ : I→ K} {q : ℕ} (hq : q=1 ∨ q=2)
    {S : Finset K} {P : K→ K[X]} {Az : K→ Finset I} {budget : ℕ}
    (pay : FamilyPayment u₀ u₁ q S P Az budget)
    (deg : ∀ z∈S,(P z).natDegree≤ wY)
    (many : ∀ z∈S,A≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z)) :
    S.card≤ budget := by
  classical
  obtain ⟨E,n,parts,cost,sub,cover,tickets,total⟩ := pay
  have prices : ∀ i,(parts i).card≤ cost i := fun i =>
    (tickets i).card_le hq (fun z hz => deg z (sub i hz)) (fun z hz => many z (sub i hz))
      (fun z hz => agree z (sub i hz)) (fun z hz => bad z (sub i hz))
  calc
    _≤(E∪Finset.univ.biUnion parts).card := Finset.card_le_card cover
    _≤ E.card+(Finset.univ.biUnion parts).card := Finset.card_union_le _ _
    _≤ E.card+(∑ i,(parts i).card) := Nat.add_le_add_left Finset.card_biUnion_le _
    _≤ E.card+(∑ i,cost i) := Nat.add_le_add_left (Finset.sum_le_sum (fun i _ => prices i)) _
    _≤_ := total

end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
end UnitOfNativeLabelPayments6407

-- Source unit OrdinaryFamilyTickets6407.lean
section UnitOfOrdinaryFamilyTickets6407
set_option Elab.async false

-- merged module NativeLabelProtocol6407
section Merged_NativeLabelProtocol6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N)
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6402MixedDegree
open B6407Table4Common B6407Table4Common.KerD45Data
open B6407HybridP64 (A BadOn6407 linePow)
open B6401FactorBound (G_val)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 5600
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

/-- The profile gate left by the existing kernel-checked factor reductions. -/
structure ResidualWindow {u₀ u₁ : I→ K} {q : ℕ} (f : Model u₀ u₁ q) : Prop where
  lower : 5242874≤ f.WF
  upper : f.WF<5872020
  weightCap : f.WF≤5613000
  seed : wYZ q f.F≤1902
  height : mixed q f.F ≤ 42 * q
  charge : B6407LabelAlphabet.charge f<187257

theorem gap_native (D : KerD45Data) :
    G_val D.W_F D.k D.Az=(D.W_F:ℤ)-1048574-(D.a1+3*D.a2+5*D.a3:ℕ)+(D.a0:ℤ) := by
  unfold G_val
  simp only [KerD45Data.a0,KerD45Data.a1,KerD45Data.a2,KerD45Data.a3]
  rfl

private theorem weight_from_shell (D : KerD45Data) (few : D.Az.card≤1482999)
    (gap : G_val D.W_F D.k D.Az<63401) :
    D.W_F≤5560971+2*D.n3 := by
  have a := D.a_sum_eq_card
  have b := D.a_le_n.2.2.2
  rw [gap_native] at gap
  push_cast at gap
  omega

private theorem nonnegative_gap (D : KerD45Data) : 0≤ G_val D.W_F D.k D.Az := by
  have a := D.a1_3a2_5a3_le
  have lo := D.hWF_lo
  have ww : wY≤ D.W_F := by norm_num [wY] at lo ⊢; omega
  have a' := Int.ofNat_le.mpr a
  push_cast [Nat.cast_sub ww] at a'
  rw [gap_native]
  norm_num [wY] at a'
  push_cast
  omega

/-- A genuine single native representative in the low agreement shell. The
ordinary high-agreement ticket handles the case where no such seed exists. -/
structure LowRepresentative {u₀ u₁ : I→ K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) : Prop where
  shell : d.D.Az.card≤1482999
  gapLo : 0≤ G_val d.D.W_F d.D.k d.D.Az
  gapHi : G_val d.D.W_F d.D.k d.D.Az≤63400
  density : 2*(d.D.W_F:ℤ)-6*wY+2< B6407Density.density d.D.k d.D.Az
  orderCap : ∀ i,d.D.k i≤3
  weightHi : d.D.W_F≤5560971+2*d.D.n3
  n3Cap : d.D.n3≤62419
  degreeHi : d.D.W_F≤5613000

theorem make_low_representative {u₀ u₁ : I→ K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (window : ResidualWindow f) (d : NativeAt f z P Az)
    (low : Az.card<1483000) (gap : G_val f.WF f.k Az<63401)
    (dense : 2*(f.WF:ℤ)-6*wY+2< B6407Density.density f.k Az) :
    LowRepresentative d := by
  have low' : d.D.Az.card≤1482999 := by rw [d.fitSet]; omega
  have gp : G_val d.D.W_F d.D.k d.D.Az<63401 := by rw [d.weight,d.orders,d.fitSet]; exact gap
  have dense' : 2*(d.D.W_F:ℤ)-6*wY+2< B6407Density.density d.D.k d.D.Az := by
    rw [d.weight,d.orders,d.fitSet]
    exact dense
  have kcap (i : I) : d.D.k i≤3 := by
    rw [d.orders]
    exact BinaryOrderCap.order_le_three (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
  have n3 : d.D.n3=(B6407LabelAlphabet.forced f).card := by
    unfold KerD45Data.n3 B6407LabelAlphabet.forced
    apply congrArg Finset.card
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,←d.orders]
    have cap := kcap i
    omega
  have n3cap : d.D.n3≤62419 := by
    have a := window.charge
    unfold B6407LabelAlphabet.charge at a
    omega
  have hi := weight_from_shell d.D low' gp
  have degHi : d.D.W_F≤5613000 := d.weight.symm ▸ window.weightCap
  exact ⟨low',nonnegative_gap d.D,by omega,dense',kcap,hi,n3cap,degHi⟩

/-- The determinant and first-component inequalities supply a genuine native
primitive syzygy or its escape branch; neither object is a caller premise. -/
theorem native_plane_or_escape (D : KerD45Data)
    (detLoad : 3*D.W_F-8*wY+1<2*(∑ i : I,detOrd (D.k i)))
    (fitLoad : 2*D.W_F-6*wY+2<∑ i∈D.Az,2*D.k i) :
    EscapeUZero D ∨ Nonempty (KerD45Syzygy D) := by
  obtain ⟨p,c,b,ne,cop,rel⟩ := D.exists_coprime_syzygy (B6407QuarticPencil.det_excess D detLoad)
  have pn : p≠0 := by
    intro hz
    subst p
    exact B6407QuarticPencil.zero_first_impossible D fitLoad
      (ne.resolve_left (not_not.mpr rfl)) (fun d => cop d (dvd_zero _))
      (fun j => by simpa using rel j)
  by_cases h : p.comp (X^2)*D.P+b.comp (X^2)+X*c.comp (X^2)=0
  · exact Or.inl ⟨p,c,b,pn,cop,rel,h⟩
  · exact Or.inr ⟨⟨p,c,b,pn,cop,rel,h⟩⟩


end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly

end Merged_NativeLabelProtocol6407

-- merged module OrdinaryFamilyTickets6407
section Merged_OrdinaryFamilyTickets6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6402HardFactor
open B6407GradedTailSource B6407GradedTailInterpolation
open BCHKSSubstitutionVanish P64LineOrder
open B6407HybridP64 (linePow eval_linePow arklibBoundPowQ)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5100
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X



end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly

end Merged_OrdinaryFamilyTickets6407
end UnitOfOrdinaryFamilyTickets6407

-- Source unit BandGeometryRep6411.lean
section UnitOfBandGeometryRep6411
namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401FactorBound (G_val)
open B6402HardFactor B6407Table4Common
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
structure GeometricRepresentative {u₀ u₁ : I→ K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) : Prop where
  gapLo : 0≤ G_val d.D.W_F d.D.k d.D.Az
  degreeHi : d.D.W_F≤5613000
  orderCap : ∀ i,d.D.k i≤3

instance {u₀ u₁ : I→ K} {q : ℕ} {f : Model u₀ u₁ q} {z : K} {P : K[X]} {Az : Finset I}
    {d : NativeAt f z P Az} : Coe (LowRepresentative d) (GeometricRepresentative d) where
  coe low := ⟨low.gapLo,low.degreeHi,low.orderCap⟩
end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
end UnitOfBandGeometryRep6411

-- Source unit ExactP0Weight6407.lean
section UnitOfExactP0Weight6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ExactP0Weight
open Polynomial B6401Params B6407Table4Common
set_option autoImplicit false
set_option maxHeartbeats 600000

private theorem combine (n u p r b m c W w : ℕ) (un : u≤ n)
    (Q : 4*n+2*p+6*w≤2*u+2*W)
    (pm : p+m+4*w≤ W) (pc : p+c+2*w≤ W)
    (rm : r+2*m+7*w≤2*W+1) (rb : r+2*b+5*w≤2*W+1)
    (qcases : 4*n≤2*u+2*b ∨ (4*n≤2*u+m+c ∧ r+2*c+3*w≤2*W+1))
    (pcases : n+u≤2*r+m ∨ (n+u≤4*p+c ∧ r+2*c+3*w≤2*W+1)) :
    2*(n-u)+5*n+11*w≤4*W+2 ∧ (r≤2*p+w → 2*(n-u)+5*n+11*w≤4*W) := by
  have small (h : r≤2*p+w) : 2*(n-u)+5*n+11*w≤4*W := by
    have B : n+u≤3*p+W-2*w := by
      rcases pcases with h | ⟨h,_⟩ <;> omega
    omega
  refine ⟨?_,small⟩
  by_cases h : r≤2*p+w
  · exact (small h).trans (Nat.le_add_right _ _)
  · have qbound : 4*n+r+5*w≤2*u+2*W+1 := by
      rcases qcases with hq | ⟨hq,rc⟩ <;> omega
    have pbound : 2*(n+u)+7*w≤3*r+2*W+1 := by
      rcases pcases with hp | ⟨hp,rc⟩ <;> omega
    omega

private theorem detailed {D : KerD45Data} (S : KerD45Syzygy D) (hP0 : S.P0≠0) :
    (5*D.n2+11*wY≤4*D.W_F+2 ∧
      (S.R.natDegree≤2*S.p.natDegree+wY → 5*D.n2+11*wY≤4*D.W_F)) ∧
    (S.M21≠0 → 2*(D.n2-S.n2U)+5*D.n2+11*wY≤4*D.W_F+2) := by
  have wlo := D.hWF_lo
  by_cases hm : S.M21=0
  · have hc : S.M10≠0 := by
      intro h
      apply hP0
      simp [KerD45Syzygy.P0,hm,h]
    have b := S.pM10_bound_of_M21_zero hm hc
    have w : wY=1048575 := rfl
    exact ⟨⟨by omega,fun _ => by omega⟩,fun h => (h hm).elim⟩
  have hu := S.U_counts_ineqs.2.1
  have hq := S.Q2_U_bound
  have hp := S.P0_U_bound hP0
  have hqp := S.two_mul_natDegree_p_add_Q2_le
  have pm := S.natDegree_p_add_M21_le hm
  have pc : S.p.natDegree+S.M10.natDegree≤ D.W_F-2*wY := by
    by_cases hc : S.M10=0
    · rw [hc,natDegree_zero,add_zero]; omega
    · exact S.natDegree_p_add_M10_le hc
  have rb : S.R.natDegree+2*S.M21.natDegree≤2*D.W_F-7*wY+1 := by
    by_cases hr : S.R=0
    · rw [hr,natDegree_zero,zero_add]
      omega
    · have e := S.natDegree_R_mul_M21_le
      rwa [natDegree_mul hr (mt (comp_X_sq_eq_zero_iff _).mp hm),natDegree_comp_X_sq] at e
  have rc (hc : S.M10≠0) : S.R.natDegree+2*S.M10.natDegree≤2*D.W_F-3*wY+1 := by
    by_cases hr : S.R=0
    · rw [hr,natDegree_zero,zero_add]
      omega
    · have e := S.natDegree_R_mul_M10_le
      rwa [natDegree_mul hr (mt (comp_X_sq_eq_zero_iff _).mp hc),natDegree_comp_X_sq] at e
  have rm : S.R.natDegree+2*S.M20.natDegree≤2*D.W_F-5*wY+1 := by
    by_cases h20 : S.M20=0
    · rw [h20,natDegree_zero,mul_zero,add_zero]
      omega
    · by_cases hr : S.R=0
      · rw [hr,natDegree_zero,zero_add]
        have e := S.natDegree_p_add_M20_le h20
        omega
      · have e := S.natDegree_R_mul_M20_le
        rwa [natDegree_mul hr (mt (comp_X_sq_eq_zero_iff _).mp h20),natDegree_comp_X_sq] at e
  have v : 2*(D.n2-S.n2U)+5*D.n2+11*wY≤4*D.W_F+2 ∧
      (S.R.natDegree≤2*S.p.natDegree+wY → 2*(D.n2-S.n2U)+5*D.n2+11*wY≤4*D.W_F) := by
    apply combine D.n2 S.n2U S.p.natDegree S.R.natDegree S.M20.natDegree S.M21.natDegree
      S.M10.natDegree D.W_F wY hu
    · omega
    · omega
    · omega
    · omega
    · omega
    · by_cases hc : S.M10=0
      · left
        simp [KerD45Syzygy.Q2,hc,natDegree_pow] at hq
        omega
      · have deg : S.Q2.natDegree≤ max (2*S.M20.natDegree) (S.M21.natDegree+S.M10.natDegree) := by
          unfold KerD45Syzygy.Q2
          exact (natDegree_add_le _ _).trans (max_le_max natDegree_pow_le natDegree_mul_le)
        rcases le_total (S.M21.natDegree+S.M10.natDegree) (2*S.M20.natDegree) with h | h
        · rw [max_eq_left h] at deg
          exact Or.inl (by omega)
        · rw [max_eq_right h] at deg
          exact Or.inr ⟨by omega,by have := rc hc; omega⟩
    · have qd := S.natDegree_q_eq_R
      have qBound : (S.q^2*S.M21).natDegree≤2*S.R.natDegree+S.M21.natDegree :=
        natDegree_mul_le.trans (Nat.add_le_add (natDegree_pow_le.trans (by rw [qd])) le_rfl)
      by_cases hc : S.M10=0
      · left
        simp only [KerD45Syzygy.P0,hc,mul_zero,zero_add] at hp
        have bound := hp.trans qBound
        omega
      · have deg : S.P0.natDegree≤ max (2*S.R.natDegree+S.M21.natDegree) (4*S.p.natDegree+S.M10.natDegree) := by
          unfold KerD45Syzygy.P0
          exact (natDegree_add_le _ _).trans (max_le_max
            (natDegree_mul_le.trans (Nat.add_le_add natDegree_pow_le le_rfl)) qBound |>.trans (by rw [max_comm]))
        rcases le_total (4*S.p.natDegree+S.M10.natDegree) (2*S.R.natDegree+S.M21.natDegree) with h | h
        · rw [max_eq_left h] at deg
          exact Or.inl (by omega)
        · rw [max_eq_right h] at deg
          exact Or.inr ⟨by omega,by have := rc hc; omega⟩
  exact ⟨⟨by have h := v.1; omega,fun low => by have h := v.2 low; omega⟩,fun _ => v.1⟩

/-- Native integer degree bounds in the nonzero P₀ branch, before row normalization. -/
theorem weight {D : KerD45Data} (S : KerD45Syzygy D) (hP0 : S.P0≠0) :
    5*D.n2+11*wY≤4*D.W_F+2 ∧
      (S.R.natDegree≤2*S.p.natDegree+wY → 5*D.n2+11*wY≤4*D.W_F) := (detailed S hP0).1





end ProximityPrize.SubmissionBinaryLower.B6407ExactP0Weight
end UnitOfExactP0Weight6407
