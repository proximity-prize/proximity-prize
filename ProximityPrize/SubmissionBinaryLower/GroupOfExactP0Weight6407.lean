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

theorem even_shape {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) :
    f.F.coeff 1=monomial 4 ((f.F.coeff 1).coeff 4)+
      monomial 2 ((f.F.coeff 1).coeff 2)+C ((f.F.coeff 1).coeff 0) := by
  have hf2 : f.F.coeff 2=0 := coeff_eq_zero_of_natDegree_lt (by rw [f.slope]; decide)
  have dz : dXBi (0 : BiPoly R)=0 := by ext j; simp [coeff_dXBi]
  have df1 : (f.F.coeff 1).derivative=0 := by
    have h := congrArg (fun g : ContactPoly R => g.coeff 2) f.invariant
    simpa [coeff_contactDeriv,hf2,dz] using h
  have c1 := congrArg (fun p : BiPoly R => p.coeff 0) df1
  have c3 := congrArg (fun p : BiPoly R => p.coeff 2) df1
  have three : (3:R[X])=1 := by
    rw [show (3:R[X])=2+1 by norm_num,CharTwo.two_eq_zero,zero_add]
  have odd₁ : (f.F.coeff 1).coeff 1=0 := by simpa [coeff_derivative] using c1
  have odd₃ : (f.F.coeff 1).coeff 3=0 := by
    simpa [coeff_derivative,three,CharTwo.two_eq_zero] using c3
  apply Polynomial.ext
  intro j
  by_cases h : 4<j
  · have hz : (f.F.coeff 1).coeff j=0 := coeff_eq_zero_of_natDegree_lt (f.quartic.symm ▸ h)
    rw [hz,coeff_add,coeff_add,coeff_monomial,coeff_monomial,Finsupp.single_apply,Finsupp.single_apply,
      if_neg (by omega : 4≠j),if_neg (by omega : 2≠j),coeff_C,if_neg (by omega : j≠0),zero_add,zero_add]
  · interval_cases j <;> simp [odd₁,odd₃]

private theorem shifted_constant {L : Type*} [Field L] (p : BiPoly (Polynomial L))
    (x : L) (y : L[X]) :
    (p.eval (C y)).comp (X+C (C x))=(lineShift p x y).coeff 0 := by
  change _=((p.comp (X+C (C y))).map (compRingHom (X+C (C x)))).coeff 0
  rw [coeff_map,coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_X,eval_C,zero_add]
  rfl

private theorem power_from_shift (p : R[X]) (x : K) (m : ℕ)
    (h : ∀ i<m,(p.comp (X+C (C x))).coeff i=0) :
    (X-C (C x))^m∣p := by
  obtain ⟨Q,hQ⟩ := X_pow_dvd_iff.mpr h
  refine ⟨Q.comp (X-C (C x)),?_⟩
  have hb := congrArg (fun f : R[X] => f.comp (X-C (C x))) hQ
  simp only [comp_assoc,add_comp,mul_comp,pow_comp,X_comp,C_comp,sub_add_cancel,comp_X] at hb
  exact hb

theorem receiver_load {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) :
    (X-C (C (BinaryIRSProfile.domain i)))^(2*f.k i-1)∣
      ((f.F.coeff 1).coeff 4)*(C (linePow u₀ u₁ q i))^4+
      ((f.F.coeff 1).coeff 2)*(C (linePow u₀ u₁ q i))^2+(f.F.coeff 1).coeff 0 := by
  let x := BinaryIRSProfile.domain i
  let y := linePow u₀ u₁ q i
  have ev : (f.F.coeff 1).eval (C y)=((f.F.coeff 1).coeff 4)*(C y)^4+
      ((f.F.coeff 1).coeff 2)*(C y)^2+(f.F.coeff 1).coeff 0 := by
    conv_lhs => rw [even_shape f]
    simp [eval_monomial,eval_add,eval_C]
  rw [←ev]
  apply power_from_shift
  intro j hj
  rw [shifted_constant]
  have e := (biOrdGE_sf0_sf1_of_twOrdGE (by decide : 0<wY) x y f.fc (f.ord i)).2 j 0 (by omega)
  rwa [←f.eq] at e

private theorem comp_coeff₂ {L : Type*} [CommRing L] [CharP L 2] (a b c y : L) :
    ((monomial 4 a+monomial 2 b+C c).comp (X+C y)).coeff 2=b := by
  have sq : (X+C y)^2=(X: L[X])^2+(C y)^2 := add_pow_char _ _ 2
  have fourth : (X+C y)^4=(X: L[X])^4+(C y)^4 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,sq,add_pow_char _ _ 2,←pow_mul,←pow_mul]
  simp only [←C_mul_X_pow_eq_monomial,add_comp,mul_comp,C_comp,pow_comp,X_comp,sq,fourth]
  simp [coeff_add,mul_add,coeff_C_mul,coeff_X_pow,←map_pow]

theorem receiver_middle {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) (high : 2≤f.k i) :
    ((f.F.coeff 1).coeff 2).eval (C (BinaryIRSProfile.domain i))=0 := by
  let x := BinaryIRSProfile.domain i
  let y := linePow u₀ u₁ q i
  have e := (biOrdGE_sf0_sf1_of_twOrdGE (by decide : 0<wY) x y f.fc (f.ord i)).2 0 2 (by omega)
  rw [←f.eq,lineShift_coeff_zero] at e
  have fe : evalXAt (f.F.coeff 1) x=
      monomial 4 (((f.F.coeff 1).coeff 4).eval (C x))+
      monomial 2 (((f.F.coeff 1).coeff 2).eval (C x))+C (((f.F.coeff 1).coeff 0).eval (C x)) := by
    conv_lhs => rw [even_shape f]
    simp [evalXAt,Polynomial.map_add,Polynomial.map_monomial,Polynomial.map_C]
  rw [fe,comp_coeff₂] at e
  exact e

theorem native_numerator_zero {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (d p : R[X]) (e : ℕ) (dd : d.natDegree≤e) (pd : p.natDegree≤wY+e)
    (sites : Finset I)
    (fit : ∀ i∈sites,p.eval (C (BinaryIRSProfile.domain i))=
      d.eval (C (BinaryIRSProfile.domain i))*linePow u₀ u₁ q i)
    (size : f.WF-(wY-1)+4*e<∑ i∈sites,min 3 (2*f.k i-1)) :
    numerator ((f.F.coeff 1).coeff 4) ((f.F.coeff 1).coeff 2) ((f.F.coeff 1).coeff 0) d p=0 := by
  let a := (f.F.coeff 1).coeff 4
  let b := (f.F.coeff 1).coeff 2
  let c := (f.F.coeff 1).coeff 0
  have dg (j : ℕ) : ((f.F.coeff 1).coeff j).natDegree≤f.WF-(wY-1+j*wY) := by
    by_cases hz : (f.F.coeff 1).coeff j=0
    · simp [hz]
    have hh := (wdeg_le_iff wY f.WF f.F).mp f.fw.le 1 j _
      (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hz)
    omega
  have aNz : a≠0 := by
    change (f.F.coeff 1).coeff 4≠0
    rw [←f.quartic,coeff_natDegree]
    apply leadingCoeff_ne_zero.mpr
    intro z
    have h := f.quartic
    rw [z,natDegree_zero] at h
    omega
  have hW : 5*wY-1≤f.WF := by
    have hw := (wdeg_le_iff wY f.WF f.F).mp f.fw.le 1 4 a.natDegree
      (show a.coeff a.natDegree≠0 by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr aNz)
    omega
  have ea : wY-1+4*wY=5*wY-1 := by decide
  have eb : wY-1+2*wY=3*wY-1 := by decide
  have da : a.natDegree≤f.WF-(5*wY-1) := by rw [←ea]; exact dg 4
  have db : b.natDegree≤f.WF-(3*wY-1) := by rw [←eb]; exact dg 2
  have dc : c.natDegree≤f.WF-(wY-1) := by simpa only [zero_mul,add_zero] using dg 0
  have cap := numerator_degree a b c d p f.WF wY e (by decide) hW da db dc dd pd
  let x : I↪R := ⟨fun i => C (BinaryIRSProfile.domain i),Polynomial.C_injective.comp BinaryIRSProfile.domain.injective⟩
  have sep (i j : I) (ne : i≠j) : IsUnit (x i-x j) := by
    change IsUnit (C (BinaryIRSProfile.domain i)-C (BinaryIRSProfile.domain j))
    rw [←map_sub]
    exact (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun k => ne (BinaryIRSProfile.domain.injective k)))).map Polynomial.C
  apply numerator_zero x sep a b c d p _ cap sites (fun i => min 3 (2*f.k i-1)) size
  intro i hi
  apply local_load a b c d p (x i) (linePow u₀ u₁ q i) _ (min_le_left _ _) (fit i hi)
  · exact (pow_dvd_pow _ (min_le_right _ _)).trans (receiver_load f i)
  · intro h
    exact receiver_middle f i (by omega)

theorem load_lower {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι→ℕ) (blind : Finset ι) :
    3*((Finset.univ : Finset ι).filter fun i => 2≤k i).card+
      ((Finset.univ : Finset ι).filter fun i => k i=1).card ≤
    (∑ i∈Finset.univ\blind,min 3 (2*k i-1))+3*blind.card := by
  classical
  have eq (i : ι) : min 3 (2*k i-1)=(if 2≤k i then 3 else 0)+(if k i=1 then 1 else 0) := by
    split_ifs <;> omega
  have all : (∑ i : ι,min 3 (2*k i-1))=
      3*((Finset.univ : Finset ι).filter fun i => 2≤k i).card+
      ((Finset.univ : Finset ι).filter fun i => k i=1).card := by
    simp_rw [eq]
    simp [Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const,nsmul_eq_mul,Nat.mul_comm]
  have total := Finset.sum_sdiff (s₁:=blind) (s₂:=(Finset.univ : Finset ι))
    (Finset.subset_univ blind) (f:=fun i => min 3 (2*k i-1))
  have bad := Finset.sum_le_sum (s:=blind) (fun i (_ : i∈blind) =>
    (min_le_left 3 (2*k i-1)))
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at bad
  omega

theorem native_blind_zero {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (d p : R[X]) (e : ℕ) (dd : d.natDegree≤e) (pd : p.natDegree≤wY+e)
    (blind : Finset I)
    (fit : ∀ i∉blind,p.eval (C (BinaryIRSProfile.domain i))=
      d.eval (C (BinaryIRSProfile.domain i))*linePow u₀ u₁ q i)
    (size : f.WF-(wY-1)+4*e+3*blind.card<
      3*((Finset.univ : Finset I).filter fun i => 2≤f.k i).card+
      ((Finset.univ : Finset I).filter fun i => f.k i=1).card) :
    numerator ((f.F.coeff 1).coeff 4) ((f.F.coeff 1).coeff 2) ((f.F.coeff 1).coeff 0) d p=0 := by
  apply native_numerator_zero f d p e dd pd (Finset.univ\blind)
    (fun i hi => fit i (Finset.mem_sdiff.mp hi).2)
  exact Nat.lt_of_add_lt_add_right (size.trans_le (load_lower f.k blind))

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

noncomputable def affineNumerator (q : ℕ) (p₀ p₁ : K[X]) : R[X] :=
  p₀.map C+C (X^q)*p₁.map C

private theorem affine_degree (q : ℕ) (p₀ p₁ : K[X]) (bound : ℕ)
    (d₀ : p₀.natDegree≤bound) (d₁ : p₁.natDegree≤bound) :
    (affineNumerator q p₀ p₁).natDegree≤bound := by
  unfold affineNumerator
  apply (natDegree_add_le _ _).trans
  refine max_le (natDegree_map_le.trans d₀) (natDegree_mul_le.trans ?_)
  simp only [natDegree_C,zero_add]
  exact natDegree_map_le.trans d₁

private theorem affine_match (q : ℕ) (p₀ p₁ d : K[X]) (u₀ u₁ : I→K) (i : I)
    (h₀ : p₀.eval (BinaryIRSProfile.domain i)=d.eval (BinaryIRSProfile.domain i)*u₀ i)
    (h₁ : p₁.eval (BinaryIRSProfile.domain i)=d.eval (BinaryIRSProfile.domain i)*u₁ i) :
    (affineNumerator q p₀ p₁).eval (C (BinaryIRSProfile.domain i))=
      (d.map C).eval (C (BinaryIRSProfile.domain i))*linePow u₀ u₁ q i := by
  simp only [affineNumerator,eval_add,eval_mul,eval_C,eval_map_apply,h₀,h₁,map_mul]
  unfold linePow
  ring

private theorem f1_coeff (D : KerD45Data) (i : Fin 3) :
    D.f1.coeff (2*i.val)=D.gj i := by
  rw [D.f1_eq_sum,Fin.sum_univ_three]
  fin_cases i <;> norm_num [coeff_add,coeff_C_mul_X_pow]

attribute [local irreducible] B6407ZeroMiddle.retained_data

theorem no_retained_seed {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (lo : 5242874≤f.WF) (hi : f.WF≤5872020)
    (d : K[X]) (dn : d≠0) (p : R[X])
    (identity : numerator ((f.F.coeff 1).coeff 4) ((f.F.coeff 1).coeff 2) ((f.F.coeff 1).coeff 0)
      (d.map C) p=0)
    (detTest : 3*f.WF-8*wY+1<2*(∑ i : I,detOrd (f.k i)))
    (z : K) (P : K[X]) (Az : Finset I)
    (deg : P.natDegree≤wY) (many : A≤Az.card)
    (fit : ∀ i∈Az,P.eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (fitTest : 2*f.WF-6*wY+2 < ∑ i∈Az,2*f.k i)
    (van : evalContact (evalZContact f.F z) P=0)
    (quart : (evalZBiPoly (f.F.coeff 1) z).natDegree=4)
    (res : resultant (evalZBiPoly (f.F.coeff 0) z) (evalZBiPoly (f.F.coeff 1) z) 5 4≠0) :
    False := by
  let D := B6407ZeroMiddle.retained_data f lo hi z P Az deg many fit van quart res
  have dt : 3*D.val.W_F-8*wY+1<2*(∑ i : I,detOrd (D.val.k i)) := by
    rw [D.property.1,D.property.2.1]
    exact detTest
  have ft : 2*D.val.W_F-6*wY+2 < ∑ i∈D.val.Az,2*D.val.k i := by
    rw [D.property.1,D.property.2.1,D.property.2.2.2.2]
    exact fitTest
  obtain ⟨s,c,b,sn,syz⟩ := native_plane D.val dt ft
  let ev := evalRingHom z
  have same : ((d.map C).map ev)=d := by
    apply Polynomial.ext
    intro i
    simp only [coeff_map,ev,Polynomial.coe_evalRingHom,eval_C]
  have spec (i : Fin 3) : (((f.F.coeff 1).coeff (2*i.val)).map ev)=D.val.gj i := by
    rw [←f1_coeff D.val i,D.property.2.2.1]
    simp [evalZBiPoly,coeff_map,ev]
  have vv := congrArg (Polynomial.map ev) identity
  simp only [numerator,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_zero,same] at vv
  have eq : numerator (D.val.gj 2) (D.val.gj 1) (D.val.gj 0) d (p.map ev)=0 := by
    unfold numerator
    rw [←spec 2,←spec 1,←spec 0]
    exact vv
  let j : K[X]→+*RatFunc K := algebraMap K[X] (RatFunc K)
  have ji : Function.Injective j := IsFractionRing.injective K[X] (RatFunc K)
  have jn : j d≠0 := fun h => dn (ji (h.trans (map_zero j).symm))
  have roots := rational_root j (D.val.gj 2) (D.val.gj 1) (D.val.gj 0) d (p.map ev) jn eq
  let t := j (p.map ev)/j d
  apply no_pencil_root j ji D.val s c b sn syz t
  · rw [Fin.sum_univ_three]
    change j (D.val.gj 0)*t^0+j (D.val.gj 1)*t^2+j (D.val.gj 2)*t^4=0
    have rr := roots.1
    change j (D.val.gj 2)*t^4+j (D.val.gj 1)*t^2+j (D.val.gj 0)=0 at rr
    linear_combination rr
  · rw [Fin.sum_univ_three]
    change j (D.val.gj 0).derivative*t^0+j (D.val.gj 1).derivative*t^2+j (D.val.gj 2).derivative*t^4=0
    have rr := roots.2
    change j (D.val.gj 2).derivative*t^4+j (D.val.gj 1).derivative*t^2+j (D.val.gj 0).derivative=0 at rr
    linear_combination rr


private theorem high_det {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι→ℕ) :
    4*((Finset.univ : Finset ι).filter fun i => 2≤k i).card≤2*(∑ i : ι,detOrd (k i)) := by
  classical
  let S := (Finset.univ : Finset ι).filter fun i => 2≤k i
  have certain : (∑ _i∈S,(2:ℕ))≤∑ i∈S,detOrd (k i) := by
    apply Finset.sum_le_sum
    intro i hi
    have h := (Finset.mem_filter.mp hi).2
    unfold detOrd
    split_ifs <;> omega
  have upper : (∑ i∈S,detOrd (k i))≤∑ i : ι,detOrd (k i) :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at certain
  change 4*S.card≤_
  omega

private theorem high_fit {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ) (k : ι→ℕ) (Az : Finset ι) (many : n≤Az.card) :
    4*(n-((Finset.univ : Finset ι).filter fun i => k i<2).card)≤∑ i∈Az,2*k i := by
  classical
  let low := (Finset.univ : Finset ι).filter fun i => k i<2
  let good := Az\low
  have cover : Az⊆good∪low := by
    intro i hi
    by_cases h : i∈low
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi,h⟩)
  have count := (Finset.card_le_card cover).trans (Finset.card_union_le good low)
  have weight : (∑ _i∈good,(4:ℕ))≤∑ i∈good,2*k i := by
    apply Finset.sum_le_sum
    intro i hi
    have out := (Finset.mem_sdiff.mp hi).2
    have hk : 2≤k i := by
      by_contra e
      exact out (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩)
    omega
  have le : (∑ i∈good,2*k i)≤∑ i∈Az,2*k i :=
    Finset.sum_le_sum_of_subset Finset.sdiff_subset
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at weight
  change 4*(n-low.card)≤_
  omega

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


/-- The odd spatial coefficient inherits the stronger local divisibility
when the shifted syzygy's ordinate section is a unit. -/
theorem off_plane_odd_dvd (D : KerD45Data) (p c b : K[X])
    (syz : ∀ j : Fin 3,p*D.Pj j+c*D.Cj j+b*D.Bj j=0) (i : I)
    (off : (shifted p c b (BinaryIRSProfile.domain i) (D.y i)).eval (BinaryIRSProfile.domain i^2)≠0)
    (j : Fin 3) :
    (X-C (BinaryIRSProfile.domain i^2))^(D.k i-j.val)∣D.Bsh (D.y i) j := by
  let x := BinaryIRSProfile.domain i
  let y := D.y i
  let u := shifted p c b x y
  have cp : IsCoprime (X-C (x^2)) u :=
    (irreducible_X_sub_C _).coprime_iff_not_dvd.mpr (mt dvd_iff_isRoot.mp off)
  have eq : u*D.Bsh y j=p*D.A0sh y j+c*D.A1sh x y j := by
    have h := shifted_syzygy D p c b syz x y j
    have e := CharTwo.add_self_eq_zero (u*D.Bsh y j)
    change p*D.A0sh y j+c*D.A1sh x y j+u*D.Bsh y j=0 at h
    linear_combination e-h
  apply cp.pow_left.dvd_of_dvd_mul_left
  rw [eq]
  exact dvd_add (dvd_mul_of_dvd_right (D.local_shifted_ords i j).1 p)
    (dvd_mul_of_dvd_right (D.local_shifted_ords i j).2.1 c)

private theorem comp_sq_small (Q : K[X]) (x : K) (m a : ℕ) (ha : a/2<m)
    (h : (X-C x)^m∣Q) :
    ((Q.comp (C x+X)).comp (X^2)).coeff a=0 := by
  by_cases parity : a%2=0
  · rw [show a=2*(a/2) by omega,comp_X_sq_coeff_even]
    exact shift_coeff_zero_of_pow_dvd _ _ _ h (a/2) ha
  · rw [show a=2*(a/2)+1 by omega,comp_X_sq_coeff_odd]

/-- Both native coefficients gain the extra ordinary order at every
off-plane point. The result uses the raw coefficient plane, including
when the chosen witness happens to be an escape. -/
theorem off_plane_orders (D : KerD45Data) (p c b : K[X])
    (syz : ∀ j : Fin 3,p*D.Pj j+c*D.Cj j+b*D.Bj j=0) (i : I)
    (off : (shifted p c b (BinaryIRSProfile.domain i) (D.y i)).eval (BinaryIRSProfile.domain i^2)≠0) :
    OrdinaryOrder (shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f0) (2*D.k i) ∧
      OrdinaryOrder (shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f1) (2*D.k i) := by
  let x := BinaryIRSProfile.domain i
  let y := D.y i
  have od (j : Fin 3) := off_plane_odd_dvd D p c b syz i off j
  constructor
  · intro a v av
    rw [D.shiftBi_f0_eq,finsetSum_coeff,finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro j _
    rw [coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    by_cases even : v=2*j.val
    · rw [if_pos even,if_neg (by omega : v≠2*j.val+1),add_zero]
      exact comp_sq_small _ _ _ _ (by omega) (D.local_shifted_ords i j).1
    · rw [if_neg even,zero_add]
      by_cases odd : v=2*j.val+1
      · rw [if_pos odd]
        exact comp_sq_small _ _ _ _ (by omega) (od j)
      · rw [if_neg odd,coeff_zero]
  · intro a v av
    rw [D.shiftBi_f1_eq,finsetSum_coeff,finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro j _
    rw [coeff_C_mul_X_pow]
    by_cases even : v=2*j.val
    · rw [if_pos even,coeff_even_odd_pair]
      split_ifs
      · exact shift_coeff_zero_of_pow_dvd _ _ _ (D.local_shifted_ords i j).2.1 (a/2) (by omega)
      · exact shift_coeff_zero_of_pow_dvd _ _ _ (od j) (a/2) (by omega)
    · rw [if_neg even,coeff_zero]

theorem off_plane_exact_four (D : KerD45Data) (p c b : K[X])
    (syz : ∀ j : Fin 3,p*D.Pj j+c*D.Cj j+b*D.Bj j=0) (i : I)
    (off : (shifted p c b (BinaryIRSProfile.domain i) (D.y i)).eval (BinaryIRSProfile.domain i^2)≠0)
    (two : D.k i=2) (shape : D.F=(C D.f0+C D.f1*X : ContactPoly K))
    (exactContact : ¬twOrdGE
      (∑ e,locC (D.f_coord e)*kerDLocalPoly (BinaryIRSProfile.domain i) (D.y i) e.val) (D.k i+1)) :
    OrdinaryOrder (shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f0) 4 ∧
    OrdinaryOrder (shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f1) 4 ∧
    (¬OrdinaryOrder (shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f0) 5 ∨
     ¬OrdinaryOrder (shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f1) 5) := by
  obtain ⟨oa,ob⟩ := off_plane_orders D p c b syz i off
  rw [two] at oa ob
  refine ⟨oa,ob,?_⟩
  obtain ⟨m,hm,_,_,n⟩ := raw_common_order D i shape exactContact (by omega)
  rcases hm with small|large
  · have mm : m=3 := by omega
    rw [mm] at n
    exact (n.elim (fun f=>f oa) (fun h=>h ob)).elim
  · have mm : m=4 := by omega
    rwa [mm] at n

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
    (initial P m).coeff j=if j≤m then (P.coeff j).coeff (m-j) else 0 := by
  classical
  rw [initial,finsetSum_coeff]
  by_cases hj : j≤m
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
    (initial P m).natDegree≤m := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [initial_coeff,if_neg (by omega)]

noncomputable def tangentPolynomial {R : Type*} [CommRing R] (f h : BiPoly R) : R[X] :=
  initial f 4+X*initial h 4

theorem tangentPolynomial_degree {R : Type*} [CommRing R] [Nontrivial R] (f h : BiPoly R) :
    (tangentPolynomial f h).natDegree≤5 := by
  unfold tangentPolynomial
  apply (natDegree_add_le _ _).trans
  exact max_le ((initial_degree _ _).trans (by decide))
    (natDegree_mul_le.trans (by rw [natDegree_X]; have := initial_degree h 4; omega))

theorem initial_residue {L : Type*} [Field L] [CharP L 2] (p q : BiPoly L) (m : ℕ)
    (e : blow p=C (X:L[X])^m*q) : initial p m=residue q := by
  apply Polynomial.ext
  intro j
  rw [initial_coeff]
  by_cases small : j≤m
  · rw [if_pos small,residual_coefficient _ _ _ _ small e]
  · rw [if_neg small,coeff_eq_zero_of_natDegree_lt ((reduced_degree_le _ _ _ e).trans_lt (by omega))]

theorem even_sum_nonzero {L : Type*} [Field L] (a b : L[X])
    (ae : ∀ i,i%2=1 → a.coeff i=0)
    (be : ∀ i,i%2=1 → b.coeff i=0) (nz : a≠0 ∨ b≠0) :
    a+X*b≠0 := by
  intro z
  have eb (i : ℕ) : b.coeff i=0 := by
    by_cases odd : i%2=1
    · exact be i odd
    · have e := congrArg (fun p : L[X] => p.coeff (i+1)) z
      rw [coeff_add,coeff_X_mul,coeff_zero,ae _ (by omega),zero_add] at e
      exact e
  have hb : b=0 := Polynomial.ext fun i => (eb i).trans (coeff_zero _).symm
  rw [hb,mul_zero,add_zero] at z
  exact nz.elim (fun n => n z) (fun n => n hb)

theorem residue_of_fitting_graph {L : Type*} [Field L] [CharP L 2]
    (m : ℕ) (f h v w : BiPoly L) (x y : L)
    (dv : blow (shiftBi x y f)=C (X:L[X])^m*v)
    (dw : blow (shiftBi x y h)=C (X:L[X])^m*w)
    (P : L[X]) (fit : P.eval x=y) (eq : f.eval P=h.eval P*P.derivative) :
    (residue v).eval ((taylor x P).coeff 1)=
      (residue w).eval ((taylor x P).coeff 1)*(taylor x P).coeff 1 := by
  have candidate : (taylor x P-C y).eval 0=0 := by simp [taylor_eval,fit]
  obtain ⟨U,u⟩ := X_dvd_iff.mpr (by simpa only [coeff_zero_eq_eval_zero] using candidate)
  have ev (a b : BiPoly L) (d : blow (shiftBi x y a)=C (X:L[X])^m*b) :
      (X:L[X])^m*b.eval U=taylor x (a.eval P) := by
    have e : (C (X:L[X])*X : BiPoly L).eval U=taylor x P-C y := by
      rw [eval_mul,eval_C,eval_X]
      exact u.symm
    have t := congrArg (fun a : BiPoly L => a.eval U) d
    simp only [blow,coe_compRingHom,eval_comp,e,eval_mul,eval_pow,eval_C,shifted_eval] at t
    exact t.symm
  have order : v.eval U=w.eval U*(taylor x P).derivative := by
    apply mul_left_cancel₀ (pow_ne_zero m X_ne_zero)
    rw [←mul_assoc,ev _ _ dv,ev _ _ dw,eq,taylor_mul,taylor_derivative]
  have J := congrArg (eval (0:L)) order
  have der : (taylor x P).derivative.eval 0=(taylor x P).coeff 1 := by
    rw [←coeff_zero_eq_eval_zero,coeff_derivative]
    simp
  rw [eval_residue v U,eval_mul,eval_residue w U,der] at J
  have first : U.eval 0=(taylor x P).coeff 1 := by
    have E := congrArg (fun p : L[X] => p.coeff 1) u
    rw [coeff_sub,coeff_C] at E
    have ed : (X*U).coeff 1=U.coeff 0 := by simpa only [Nat.zero_add] using coeff_X_mul U 0
    rw [if_neg (by decide : (1:ℕ)≠0),sub_zero,ed,coeff_zero_eq_eval_zero] at E
    exact E.symm
  rwa [first] at J


/-- A single explicit quartic-initial-form equation for the tangent of
every fitting graph at the given off-plane native centre. -/
theorem native_explicit_tangent (D : KerD45Data) (p c b : K[X])
    (syz : ∀ j : Fin 3,p*D.Pj j+c*D.Cj j+b*D.Bj j=0) (i : I)
    (off : (shifted p c b (BinaryIRSProfile.domain i) (D.y i)).eval (BinaryIRSProfile.domain i^2)≠0)
    (two : D.k i=2) (shape : D.F=(C D.f0+C D.f1*X : ContactPoly K))
    (exactContact : ¬twOrdGE
      (∑ e,locC (D.f_coord e)*kerDLocalPoly (BinaryIRSProfile.domain i) (D.y i) e.val) (D.k i+1)) :
    let x := BinaryIRSProfile.domain i
    let y := D.y i
    let G := tangentPolynomial (shiftBi x y D.f0) (shiftBi x y D.f1)
    G≠0 ∧ G.natDegree≤5 ∧ ∀ P : K[X],P.eval x=y →
      D.f0.eval P=D.f1.eval P*P.derivative →
      G.eval ((taylor x P).coeff 1)=0 := by
  intro x y G
  obtain ⟨oa,ob,ex⟩ := off_plane_exact_four D p c b syz i off two shape exactContact
  obtain ⟨v,dv⟩ := blow_divisible _ 4 oa
  obtain ⟨w,dw⟩ := blow_divisible _ 4 ob
  have gv := initial_residue _ _ _ dv
  have gw := initial_residue _ _ _ dw
  have eq : G=residue v+X*residue w := by unfold G tangentPolynomial; rw [gv,gw]
  have ev := residual_even _ v 4
    (fun j odd bound => native_shift_constant_parity D i (4-j) j (by omega) odd) dv
  have ew := residual_even _ w 4
    (fun j odd _ => by rw [native_shift_slope_parity D i j odd,coeff_zero]) dw
  have n := ex.elim (fun t => Or.inl (reduced_nonzero_of_exact _ _ _ oa t dv))
    (fun t => Or.inr (reduced_nonzero_of_exact _ _ _ ob t dw))
  refine ⟨eq.symm ▸ even_sum_nonzero _ _ ev ew n,tangentPolynomial_degree _ _,?_⟩
  intro P fit graph
  have root := residue_of_fitting_graph 4 D.f0 D.f1 v w x y dv dw P fit graph
  rw [eq,eval_add,eval_mul,eval_X,root,mul_comm ((taylor x P).coeff 1),CharTwo.add_self_eq_zero]

theorem initial_map {R S : Type*} [CommRing R] [CommRing S]
    (e : R→+*S) (P : BiPoly R) (m : ℕ) :
    (initial P m).map e=initial (P.map (Polynomial.mapRingHom e)) m := by
  unfold initial
  rw [Polynomial.map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Polynomial.map_monomial]
  simp only [coeff_map,Polynomial.coe_mapRingHom]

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

/-- One polynomial before seed specialization, shared by all fitting
witnesses at the fixed site. -/
noncomputable def seedEquation {L : Type*} [Field L] (F : ContactPoly (Polynomial L))
    (x : L) (y : L[X]) : Polynomial (Polynomial L) :=
  tangentPolynomial (lineShift (F.coeff 0) x y) (lineShift (F.coeff 1) x y)

theorem seedEquation_specialize {L : Type*} [Field L] (F : ContactPoly (Polynomial L))
    (x : L) (y : L[X]) (z : L) :
    (seedEquation F x y).map (evalRingHom z)=
      tangentPolynomial (shiftBi x (y.eval z) (evalZBiPoly (F.coeff 0) z))
        (shiftBi x (y.eval z) (evalZBiPoly (F.coeff 1) z)) := by
  unfold seedEquation tangentPolynomial
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_X,initial_map,initial_map]
  change initial (evalZBiPoly (lineShift _ x y) z) 4+
    X*initial (evalZBiPoly (lineShift _ x y) z) 4=_
  rw [seed_line_shift,seed_line_shift]

theorem seedEquation_tangent_degree {L : Type*} [Field L] (F : ContactPoly (Polynomial L))
    (x : L) (y : L[X]) : (seedEquation F x y).natDegree≤5 :=
  tangentPolynomial_degree _ _

theorem seedEquation_seed_degree {L : Type*} [Field L] [CharP L 2]
    (F : ContactPoly (Polynomial L)) (x : L) (y : L[X]) (q H : ℕ)
    (hf : mixed q F≤H) (hy : y.natDegree≤q) (j : ℕ) :
    ((seedEquation F x y).coeff j).natDegree≤H := by
  have slice (k : ℕ) : P64Found.WtLE 0 q 1 H (F.coeff k) := by
    intro a b l hc
    let p := ((F.coeff k).coeff b).coeff a
    have ne : p.coeff l≠0 := hc
    have low := le_natDegree_of_ne_zero ne
    have hi := (mixed_le_iff q H F).mp hf k b a (fun e : p=0 => ne (by rw [e,coeff_zero]))
    change p.natDegree+q*(b+k)≤H at hi
    simp only [zero_mul,zero_add,one_mul]
    rw [Nat.mul_add] at hi
    omega
  have initialCap (k i : ℕ) :
      ((initial (lineShift (F.coeff k) x y) 4).coeff i).natDegree≤H := by
    rw [initial_coeff]
    split_ifs
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro n nn
      by_contra nz
      have h := P64C6Weights.lineShift_weight (F.coeff k) x y q H (slice k) hy (4-i) i n nz
      simp only [zero_mul,zero_add,one_mul] at h
      omega
    · simp
  unfold seedEquation tangentPolynomial
  rw [coeff_add]
  apply (natDegree_add_le _ _).trans
  apply max_le (initialCap 0 j)
  cases j with
  | zero => simp
  | succ i =>
    rw [coeff_X_mul]
    exact initialCap 1 i

/-- The seed-dependent equation specializes to a nonzero degree-at-most-five
constraint at every retained off-plane order-two centre. -/
theorem seedEquation_native_roots (D : KerD45Data) (F : ContactPoly (Polynomial K))
    (z : K) (y : K[X]) (i : I) (hy : y.eval z=D.y i)
    (f0 : evalZBiPoly (F.coeff 0) z=D.f0) (f1 : evalZBiPoly (F.coeff 1) z=D.f1)
    (p c b : K[X]) (syz : ∀ j : Fin 3,p*D.Pj j+c*D.Cj j+b*D.Bj j=0)
    (off : (shifted p c b (BinaryIRSProfile.domain i) (D.y i)).eval (BinaryIRSProfile.domain i^2)≠0)
    (two : D.k i=2) (shape : D.F=(C D.f0+C D.f1*X : ContactPoly K))
    (exactContact : ¬twOrdGE
      (∑ e,locC (D.f_coord e)*kerDLocalPoly (BinaryIRSProfile.domain i) (D.y i) e.val) (D.k i+1)) :
    let G := (seedEquation F (BinaryIRSProfile.domain i) y).map (evalRingHom z)
    G≠0 ∧ G.roots.toFinset.card≤5 ∧ ∀ P : K[X],P.eval (BinaryIRSProfile.domain i)=D.y i →
      D.f0.eval P=D.f1.eval P*P.derivative →
      (taylor (BinaryIRSProfile.domain i) P).coeff 1∈G.roots.toFinset := by
  intro G
  have ge : G=tangentPolynomial (shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f0)
      (shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f1) := by
    unfold G
    rw [seedEquation_specialize,hy,f0,f1]
  obtain ⟨ne,cap,roots⟩ := native_explicit_tangent D p c b syz i off two shape exactContact
  rw [ge]
  exact ⟨ne,(Multiset.toFinset_card_le _).trans ((card_roots' _).trans cap),
    fun P fit graph => Multiset.mem_toFinset.mpr ((mem_roots ne).mpr (roots P fit graph))⟩

open B6402HardFactor
open B6407HybridP64 (linePow eval_linePow)

/-- The polynomial constrains the tangents of actual original witnesses
at every seed admitting the stated retained native data. -/
theorem seedEquation_original_roots {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (D : KerD45Data) (z : K) (i : I)
    (df : D.F=evalZContact f.F z)
    (centre : D.y i=u₀ i+z^q*u₁ i)
    (p c b : K[X]) (syz : ∀ j : Fin 3,p*D.Pj j+c*D.Cj j+b*D.Bj j=0)
    (off : (shifted p c b (BinaryIRSProfile.domain i) (D.y i)).eval (BinaryIRSProfile.domain i^2)≠0)
    (two : D.k i=2) (shape : D.F=(C D.f0+C D.f1*X : ContactPoly K))
    (exactContact : ¬twOrdGE
      (∑ e,locC (D.f_coord e)*kerDLocalPoly (BinaryIRSProfile.domain i) (D.y i) e.val) (D.k i+1)) :
    let G := (seedEquation f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)).map (evalRingHom z)
    G≠0 ∧ G.roots.toFinset.card≤5 ∧ ∀ P : K[X],
      P.eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i →
      evalContact (evalZContact f.F z) P=0 →
      (taylor (BinaryIRSProfile.domain i) P).coeff 1∈G.roots.toFinset := by
  have f0 : evalZBiPoly (f.F.coeff 0) z=D.f0 := by
    rw [KerD45Data.f0,df]
    simp only [evalZContact,evalZBiPoly,coeff_map,Polynomial.coe_mapRingHom]
  have f1 : evalZBiPoly (f.F.coeff 1) z=D.f1 := by
    rw [KerD45Data.f1,df]
    simp only [evalZContact,evalZBiPoly,coeff_map,Polynomial.coe_mapRingHom]
  obtain ⟨ne,card,roots⟩ := seedEquation_native_roots D f.F z (linePow u₀ u₁ q i) i
    (by rw [eval_linePow,centre]) f0 f1 p c b syz off two shape exactContact
  refine ⟨ne,card,?_⟩
  intro P fit van
  apply roots P (fit.trans centre.symm)
  rw [←df,shape] at van
  simp only [evalContact,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,
    eval_add,eval_mul,eval_C,eval_X,Polynomial.coe_evalRingHom] at van
  have c0 := CharTwo.add_self_eq_zero (D.f1.eval P*P.derivative)
  linear_combination van-c0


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
  ∑ k : Fin m,if r*(m-k.val)≤k.val then
    (k.val-r*(m-k.val)+1)*(T-H*(m-k.val)+1) else 0

private theorem filtered_sum {ι : Type*} [Fintype ι] (p : ι→Prop) [DecidablePred p]
    (f : ι→ℕ) : (∑ i : {i // p i},f i.val)=∑ i : ι,if p i then f i else 0 := by
  let e := Equiv.sumCompl p
  have h := Fintype.sum_equiv e (fun s => Sum.elim (fun i : {i // p i} => f i.val)
    (fun _ : {i // ¬p i} => 0) s) (fun i => if p i then f i else 0) (by
      intro s
      cases s with
      | inl i => simp [e,Equiv.sumCompl_apply_inl,i.property]
      | inr i => simp [e,Equiv.sumCompl_apply_inr,i.property])
  simpa only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.sum_const_zero,add_zero] using h

private theorem count_split {ι : Type*} [Fintype ι] (p : ι→Prop) [DecidablePred p]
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

private theorem jet_box {w q W T d : ℕ} (v : Columns w q W T d→K)
    (x : K) (y : K[X]) (hy : y.natDegree≤q) (seed : q*d≤T) (k : ℕ) :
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
  by_cases high : D<j
  · rw [coeff_eq_zero_of_natDegree_lt (p.1.trans_lt high),coeff_eq_zero_of_natDegree_lt (q.1.trans_lt high)]
  apply Polynomial.ext
  intro a
  by_cases h : H<a
  · rw [coeff_eq_zero_of_natDegree_lt ((p.2 j).trans_lt h),coeff_eq_zero_of_natDegree_lt ((q.2 j).trans_lt h)]
  exact same ⟨j,by omega⟩ ⟨a,by omega⟩

/-- Every jet below the marked site's ordinary order is inactive. -/
theorem inactive_below_marked_order (m r k : ℕ) (lt : k<m-m/(r+1)) :
    ¬r*(m-k)≤k := by
  intro le
  have km : k≤m := (lt.trans_le (Nat.sub_le _ _)).le
  have step : (m-k)*(r+1)≤m := by
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm (m-k) r]
    exact (Nat.add_le_add_right le _).trans_eq (Nat.add_sub_of_le km)
  have div : m-k≤m/(r+1) := (Nat.le_div_iff_mul_le (Nat.succ_pos r)).mpr step
  omega

/-- The ordinary equations are imposed on unmarked points. At each marked
point every tangent jet below order m is a multiple of the required power. -/
theorem interpolate_with_marked_order {I : Type*} [Fintype I] [DecidableEq I] {w q W T d m r H : ℕ}
    (x : I→K) (y : I→K[X]) (hy : ∀ i,(y i).natDegree≤q)
    (E : Finset I) (tangent : I→Polynomial K[X])
    (nonzero : ∀ i∈E,tangent i≠0) (bounded : ∀ i∈E,InBox (tangent i) r H)
    (span : w*d≤W) (seed : q*d≤T) (height : H*m≤T)
    (fee : Fintype.card {i : I // i∉E}*ordinaryCost m q T+E.card*markedCost m T <
      Fintype.card (Columns w q W T d)+E.card*multiplierGain m r T H) :
    ∃ G : BiPoly (Polynomial K),G≠0 ∧ G.natDegree≤d ∧
      (∀ j i,((G.coeff j).coeff i).natDegree≤T) ∧
      (∀ z (P : K[X]),P.natDegree≤w → (triEval G z P).natDegree≤W) ∧
      (∀ i∉E,P64LineOrder.OrdGE G (x i) (y i) m) ∧
      (∀ i∈E,P64LineOrder.OrdGE G (x i) (y i) (m-m/(r+1))) ∧
      ∀ i∈E,∀ k<m,(tangent i)^(m-k)∣initial (P64LineOrder.lineShift G (x i) (y i)) k := by
  classical
  let C₀ := Columns w q W T d
  let good := {i : I // i∉E}
  let active (k : Fin m) := r*(m-k.val)≤k.val
  let low := {k : Fin m // ¬active k}
  let high := {k : Fin m // active k}
  let L := E × high
  let R₀ := OrdRows (fun _ : good => m) q T
  let R₁ := Σ ik : E × low, Box ik.2.val.val T
  let shifted (i : I) : (C₀→K)→ₗ[K]BiPoly (Polynomial K) :=
    (P64C6Flat.lineShiftLM (x i) (y i)).comp (polyLinear w q W T d)
  let O : (C₀→K)→ₗ[K]((R₀ ⊕ R₁)→K) :=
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
  have jcap (j : L) (v : C₀→K) : InBox (jet j v) (D j+d₁ j) (ZH j+h₁ j) := by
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
  have low_zero (i : I) (hi : i∈E) (l : ℕ) (lm : l<m) (ac : ¬r*(m-l)≤l) :
      initial (P64LineOrder.lineShift (poly u) (x i) (y i)) l=0 := by
    let t : Fin m := ⟨l,lm⟩
    apply boxed_ext (jet_box u (x i) (y i) (hy i) seed l) (by constructor <;> simp)
    intro j b
    have row := congrFun oo (.inr ⟨(⟨i,hi⟩,⟨t,ac⟩),j,b⟩)
    change ((initial (P64LineOrder.lineShift (poly u) (x i) (y i)) l).coeff j.val).coeff b.val=0 at row
    simpa only [coeff_zero] using row
  have zero : poly (0 : C₀→K)=0 := (polyLinear w q W T d).map_zero
  refine ⟨poly u,fun h => un (poly_injective w q W T d (h.trans zero.symm)),poly_degree u,
    (poly_solve_degrees u span).1,?_,?_,?_,?_⟩
  · intro z P pd
    exact BCHKSSubstitutionVanish.triEval_natDegree_le_of_weighted_X_cap _ z P w W pd
      (poly_solve_degrees u span).2
  · intro i ni a j aj
    apply Polynomial.ext
    intro b
    rw [coeff_zero]
    by_cases big : T-q*j<b
    · exact coeff_eq_zero_of_natDegree_lt ((shifted_seed_cap u (x i) (y i) (hy i) seed j a).trans_lt big)
    · have jl : j<m := by omega
      have al : a<m-j := by omega
      have bl : b<T-q*j+1 := by omega
      let jdx : R₀ := ⟨⟨i,ni⟩,⟨j,jl⟩,⟨a,al⟩,⟨b,bl⟩⟩
      exact congrFun oo (.inl jdx)
  · intro i hi a j small
    have z := low_zero i hi (a+j) (small.trans_le (Nat.sub_le _ _)) (inactive_below_marked_order m r (a+j) small)
    have e := congrArg (fun p : Polynomial K[X] => p.coeff j) z
    rw [initial_coeff,if_pos (by omega : j≤a+j),show a+j-j=a by omega,coeff_zero] at e
    exact e
  · intro i hi l lm
    let t : Fin m := ⟨l,lm⟩
    by_cases ac : active t
    · exact jj (⟨⟨i,hi⟩,⟨t,ac⟩⟩ : L)
    · rw [low_zero i hi l lm ac]
      exact dvd_zero _

/-- The ordinary equations are imposed on unmarked points. At each marked
point every tangent jet below order m is a multiple of the required power. -/
theorem interpolate_with_variable_orders {I : Type*} [Fintype I] [DecidableEq I] {w q W T d m H : ℕ}
    (x : I→K) (y : I→K[X]) (hy : ∀ i,(y i).natDegree≤q)
    (E : Finset I) (r : I→ℕ) (tangent : I→Polynomial K[X])
    (nonzero : ∀ i∈E,tangent i≠0) (bounded : ∀ i∈E,InBox (tangent i) (r i) H)
    (span : w*d≤W) (seed : q*d≤T) (height : H*m≤T)
    (fee : Fintype.card {i : I // i∉E}*ordinaryCost m q T+E.card*markedCost m T <
      Fintype.card (Columns w q W T d)+(∑ i : E,multiplierGain m (r i.val) T H)) :
    ∃ G : BiPoly (Polynomial K),G≠0 ∧ G.natDegree≤d ∧
      (∀ j i,((G.coeff j).coeff i).natDegree≤T) ∧
      (∀ z (P : K[X]),P.natDegree≤w → (triEval G z P).natDegree≤W) ∧
      (∀ i∉E,P64LineOrder.OrdGE G (x i) (y i) m) ∧
      (∀ i∈E,P64LineOrder.OrdGE G (x i) (y i) (m-m/(r i+1))) ∧
      ∀ i∈E,∀ k<m,(tangent i)^(m-k)∣initial (P64LineOrder.lineShift G (x i) (y i)) k := by
  classical
  let C₀ := Columns w q W T d
  let good := {i : I // i∉E}
  let active (i : E) (k : Fin m) := r i.val*(m-k.val)≤k.val
  let low (i : E) := {k : Fin m // ¬active i k}
  let high (i : E) := {k : Fin m // active i k}
  let L := Σ i : E,high i
  let R₀ := OrdRows (fun _ : good => m) q T
  let R₁ := Σ ik : (Σ i : E,low i), Box ik.2.val.val T
  let shifted (i : I) : (C₀→K)→ₗ[K]BiPoly (Polynomial K) :=
    (P64C6Flat.lineShiftLM (x i) (y i)).comp (polyLinear w q W T d)
  let O : (C₀→K)→ₗ[K]((R₀ ⊕ R₁)→K) :=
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
  let d₁ (j : L) := r j.1.val*(m-k j)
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
  have jcap (j : L) (v : C₀→K) : InBox (jet j v) (D j+d₁ j) (ZH j+h₁ j) := by
    rw [dx,hx]
    exact jet_box v (x j.1.val) (y j.1.val) (hy j.1.val) seed (k j)
  have card₀ : Fintype.card R₀=Fintype.card good*ordinaryCost m q T := by
    rw [ord_row_count]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,ordinaryCost]
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (m-j)*(T-q*j+1)) m]
  have card₁ : Fintype.card R₁=∑ i : E,∑ j : low i,(j.val.val+1)*(T+1) := by
    simp only [R₁,Fintype.card_sigma,Fintype.sum_sigma,Fintype.card_prod,Fintype.card_fin]
  have cost : (∑ j : L,(D j+d₁ j+1)*(ZH j+h₁ j+1))=
      ∑ i : E,∑ j : high i,(j.val.val+1)*(T+1) := by
    simp only [dx,hx,k,L,Fintype.sum_sigma]
  have gain : (∑ j : L,(D j+1)*(ZH j+1))=∑ i : E,multiplierGain m (r i.val) T H := by
    simp only [D,ZH,d₁,h₁,k,L,Fintype.sum_sigma,multiplierGain]
    apply Finset.sum_congr rfl
    intro i _
    exact filtered_sum (active i)
      (fun j : Fin m => (j.val-r i.val*(m-j.val)+1)*(T-H*(m-j.val)+1))
  have total : (∑ i : E,∑ j : low i,(j.val.val+1)*(T+1))+
      (∑ i : E,∑ j : high i,(j.val.val+1)*(T+1))=E.card*markedCost m T := by
    rw [←Finset.sum_add_distrib]
    have eq : (∑ i : E,((∑ j : low i,(j.val.val+1)*(T+1))+(∑ j : high i,(j.val.val+1)*(T+1)))) =
        ∑ _i : E,∑ j : Fin m,(j.val+1)*(T+1) := by
      exact Finset.sum_congr rfl (fun i _ => count_split (active i) (fun j => (j.val+1)*(T+1)))
    rw [eq]
    simp only [markedCost,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,Nat.cast_id]
  have sc : Fintype.card (R₀⊕R₁)+(∑ j : L,(D j+d₁ j+1)*(ZH j+h₁ j+1)) <
      Fintype.card C₀+(∑ j : L,(D j+1)*(ZH j+1)) := by
    rw [Fintype.card_sum,card₀,card₁,cost,gain,add_assoc,total]
    exact fee
  obtain ⟨u,un,oo,jj⟩ := exists_interpolant_with_tail_boxes O jet tail D ZH d₁ h₁
    (fun j => pow_ne_zero _ (nonzero _ j.1.property)) hcap jcap sc
  have low_zero (i : I) (hi : i∈E) (l : ℕ) (lm : l<m) (ac : ¬r i*(m-l)≤l) :
      initial (P64LineOrder.lineShift (poly u) (x i) (y i)) l=0 := by
    let t : Fin m := ⟨l,lm⟩
    apply boxed_ext (jet_box u (x i) (y i) (hy i) seed l) (by constructor <;> simp)
    intro j b
    have row := congrFun oo (.inr ⟨⟨⟨i,hi⟩,⟨t,ac⟩⟩,j,b⟩)
    change ((initial (P64LineOrder.lineShift (poly u) (x i) (y i)) l).coeff j.val).coeff b.val=0 at row
    simpa only [coeff_zero] using row
  have zero : poly (0 : C₀→K)=0 := (polyLinear w q W T d).map_zero
  refine ⟨poly u,fun h => un (poly_injective w q W T d (h.trans zero.symm)),poly_degree u,
    (poly_solve_degrees u span).1,?_,?_,?_,?_⟩
  · intro z P pd
    exact BCHKSSubstitutionVanish.triEval_natDegree_le_of_weighted_X_cap _ z P w W pd
      (poly_solve_degrees u span).2
  · intro i ni a j aj
    apply Polynomial.ext
    intro b
    rw [coeff_zero]
    by_cases big : T-q*j<b
    · exact coeff_eq_zero_of_natDegree_lt ((shifted_seed_cap u (x i) (y i) (hy i) seed j a).trans_lt big)
    · have jl : j<m := by omega
      have al : a<m-j := by omega
      have bl : b<T-q*j+1 := by omega
      let jdx : R₀ := ⟨⟨i,ni⟩,⟨j,jl⟩,⟨a,al⟩,⟨b,bl⟩⟩
      exact congrFun oo (.inl jdx)
  · intro i hi a j small
    have z := low_zero i hi (a+j) (small.trans_le (Nat.sub_le _ _)) (inactive_below_marked_order m (r i) (a+j) small)
    have e := congrArg (fun p : Polynomial K[X] => p.coeff j) z
    rw [initial_coeff,if_pos (by omega : j≤a+j),show a+j-j=a by omega,coeff_zero] at e
    exact e
  · intro i hi l lm
    let t : Fin m := ⟨l,lm⟩
    by_cases ac : active ⟨i,hi⟩ t
    · exact jj (⟨⟨i,hi⟩,⟨t,ac⟩⟩ : L)
    · rw [low_zero i hi l lm ac]
      exact dvd_zero _

/-- The ordinary equations are imposed on unmarked points. At each marked
point every tangent jet below order m is a multiple of the required power. -/
theorem interpolate {I : Type*} [Fintype I] [DecidableEq I] {w q W T d m r H : ℕ}
    (x : I→K) (y : I→K[X]) (hy : ∀ i,(y i).natDegree≤q)
    (E : Finset I) (tangent : I→Polynomial K[X])
    (nonzero : ∀ i∈E,tangent i≠0) (bounded : ∀ i∈E,InBox (tangent i) r H)
    (span : w*d≤W) (seed : q*d≤T) (height : H*m≤T)
    (fee : Fintype.card {i : I // i∉E}*ordinaryCost m q T+E.card*markedCost m T <
      Fintype.card (Columns w q W T d)+E.card*multiplierGain m r T H) :
    ∃ G : BiPoly (Polynomial K),G≠0 ∧ G.natDegree≤d ∧
      (∀ j i,((G.coeff j).coeff i).natDegree≤T) ∧
      (∀ z (P : K[X]),P.natDegree≤w → (triEval G z P).natDegree≤W) ∧
      (∀ i∉E,P64LineOrder.OrdGE G (x i) (y i) m) ∧
      ∀ i∈E,∀ k<m,(tangent i)^(m-k)∣initial (P64LineOrder.lineShift G (x i) (y i)) k := by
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
    (jets : ∀ k<m,g^(m-k)∣initial (P64LineOrder.lineShift G x y) k) :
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
  have jet (k : ℕ) (km : k<m) : g^(m-k)∣(Polynomial.Bivariate.swap (spatialBlow Q)).coeff k := by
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
theorem capture {K I : Type*} [Field K] (x : I↪K) (y : I→K[X])
    (G : BiPoly (Polynomial K)) (z : K) (P : K[X]) (m W : ℕ) (fit E : Finset I)
    (g : I→Polynomial K[X])
    (agree : ∀ i∈fit,P.eval (x i)=(y i).eval z)
    (ord : ∀ i∉E,P64LineOrder.OrdGE G (x i) (y i) m)
    (jets : ∀ i∈E,∀ k<m,(g i)^(m-k)∣initial (P64LineOrder.lineShift G (x i) (y i)) k)
    (tan : ∀ i∈E,i∈fit → ((g i).map (evalRingHom z)).eval ((taylor (x i) P).coeff 1)=0)
    (degree : (triEval G z P).natDegree≤W) (load : W<m*fit.card) :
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

private theorem complement_card {ι : Type*} [Fintype ι] [DecidableEq ι] (s : Finset ι) :
    Fintype.card {i : ι // i∉s}+s.card=Fintype.card ι := by
  have h := Fintype.card_congr (Equiv.sumCompl (fun i => i∈s))
  rw [Fintype.card_sum,Fintype.card_coe,add_comm] at h
  exact h

/-- This receipt describes the retained native syzygy and exact local order
at one fixed site and seed. It does not depend on the chosen fitting graph. -/
def OffPlaneAt {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (z : K) (i : I) : Prop :=
  ∃ (D : KerD45Data) (p c b : K[X]),
    D.F=evalZContact f.F z ∧ D.y i=u₀ i+z^q*u₁ i ∧
    (∀ j : Fin 3,p*D.Pj j+c*D.Cj j+b*D.Bj j=0) ∧
    (shifted p c b (BinaryIRSProfile.domain i) (D.y i)).eval (BinaryIRSProfile.domain i^2)≠0 ∧
    D.k i=2 ∧ D.F=(C D.f0+C D.f1*X : ContactPoly K) ∧
    ¬twOrdGE (∑ e,locC (D.f_coord e)*kerDLocalPoly (BinaryIRSProfile.domain i) (D.y i) e.val) (D.k i+1)

noncomputable def siteTangent {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) :=
  seedEquation f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)

private theorem receipt_roots {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (z : K) (i : I)
    (receipt : OffPlaneAt f z i) :
    let G := (siteTangent f i).map (evalRingHom z)
    G≠0 ∧ ∀ P : K[X],P.eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i →
      evalContact (evalZContact f.F z) P=0 →
      G.eval ((taylor (BinaryIRSProfile.domain i) P).coeff 1)=0 := by
  intro G
  obtain ⟨D,p,c,b,df,y,syz,off,two,shape,exactOrder⟩ := receipt
  obtain ⟨ne,_,roots⟩ := seedEquation_original_roots f D z i df y p c b syz off two shape exactOrder
  exact ⟨ne,fun P fit van => (mem_roots ne).mp (Multiset.mem_toFinset.mp (roots P fit van))⟩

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

/-- A scalar seed polynomial recording whether the shifted section of the
generic coefficient plane vanishes at the fixed receiver node. -/
noncomputable def seedSection {u₀ u₁ : I→K} {q : ℕ}
    (p c b : K[X][X]) (i : I) : K[X] :=
  (b+C (C (BinaryIRSProfile.domain i))*c+C (linePow u₀ u₁ q i)*p).eval
    (C (BinaryIRSProfile.domain i^2))

theorem seedSection_specialize {u₀ u₁ : I→K} {q : ℕ}
    (p c b : K[X][X]) (i : I) (z : K) :
    (seedSection (u₀:=u₀) (u₁:=u₁) (q:=q) p c b i).eval z =
      (B6407OffPlaneTangent.shifted (p.map (evalRingHom z)) (c.map (evalRingHom z))
        (b.map (evalRingHom z)) (BinaryIRSProfile.domain i) (u₀ i+z^q*u₁ i)).eval
          (BinaryIRSProfile.domain i^2) := by
  let t := b+C (C (BinaryIRSProfile.domain i))*c+C (linePow u₀ u₁ q i)*p
  have eq := Polynomial.eval_map_apply (p:=t) (f:=evalRingHom z) (C (BinaryIRSProfile.domain i^2))
  simpa [seedSection,B6407OffPlaneTangent.shifted,t,Polynomial.map_add,Polynomial.map_mul,
    Polynomial.map_C,eval_linePow] using eq.symm

noncomputable def pivot {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (i : I) (a b j : ℕ) : K[X] :=
  (twCoeff (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc) a b).coeff j

theorem pivot_exists {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) :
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

theorem pivot_degree {u₀ u₁ : I→K} {q H : ℕ} (f : Model u₀ u₁ q) (hf : mixed q f.F≤H)
    (i : I) (a b j : ℕ) : (pivot f i a b j).natDegree≤H := by
  unfold pivot twCoeff
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_contra nz
  have cap := factor_series (by decide : 0<wY) (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)
    (B6407HybridP64.linePow_natDegree_le u₀ u₁ q i) f.fc f.F f.eq hf f.degree a
  have goal := cap.seed j b n nz
  simp only [zero_mul,zero_add,one_mul] at goal
  omega

theorem supply_at_retained_seed {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (lo : 5242874≤f.WF) (hi : f.WF≤5872020)
    (p c b : K[X][X]) (syz : ∀ j : Fin 3,p*PjZ f.fc j+c*CjZ f.fc j+b*BjZ f.fc j=0)
    (z : K) (P : K[X]) (Az : Finset I)
    (pd : P.natDegree≤wY) (pa : A≤Az.card)
    (fit : ∀ i∈Az,P.eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (van : evalContact (evalZContact f.F z) P=0)
    (quart : (evalZBiPoly (f.F.coeff 1) z).natDegree=4)
    (res : resultant (evalZBiPoly (f.F.coeff 0) z) (evalZBiPoly (f.F.coeff 1) z) 5 4≠0)
    (i : I) (hk : f.k i=2)
    (off : (seedSection (u₀:=u₀) (u₁:=u₁) (q:=q) p c b i).eval z≠0)
    (j₁ j₂ j₃ : ℕ) (tot : j₁+j₂=f.k i) (pivotLive : (pivot f i j₁ j₂ j₃).eval z≠0) :
    OffPlaneAt f z i := by
  let D := (B6407ZeroMiddle.retained_data f lo hi z P Az pd pa fit van quart res).val
  have W : D.W_F=f.WF := rfl
  have fc (e : KerDIdx wY f.WF 1) :
      (f.fc e).eval z=D.f_coord ⟨e.val,by rw [W]; exact e.property⟩ := rfl
  have yd : D.y i=u₀ i+z^q*u₁ i := rfl
  have kd : D.k i=f.k i := rfl
  have df : D.F=evalZContact f.F z := by
    rw [f.eq,evalZContact_sum_kerD,KerD45Data.F]
    rfl
  have sd (j : Fin 3) : (p.map (evalRingHom z))*D.Pj j+
      (c.map (evalRingHom z))*D.Cj j+(b.map (evalRingHom z))*D.Bj j=0 := by
    have h := congrArg (Polynomial.map (evalRingHom z)) (syz j)
    simpa only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_zero,map_PjZ f.fc j z D W fc,
      map_CjZ f.fc j z D W fc,map_BjZ f.fc j z D W fc] using h
  have slope : D.F.natDegree≤1 := by
    rw [df]
    unfold evalZContact
    exact natDegree_map_le.trans f.slope.le
  have shape : D.F=(C D.f0+C D.f1*X : ContactPoly K) := by
    apply Polynomial.ext
    intro j
    rcases j with _|⟨j⟩
    · simp [KerD45Data.f0,KerD45Data.f1]
    rcases j with _|⟨j⟩
    · simp [KerD45Data.f0,KerD45Data.f1,coeff_mul_X]
    rw [coeff_eq_zero_of_natDegree_lt (slope.trans_lt (by omega))]
    simp [coeff_mul_X]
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
    rw [evalZLocal_mul,evalZLocal_locC,evalZLocal_kerDLocalPoly,eval_linePow]
  have pivotEq := congrArg (fun Q : LocalPoly K => (twCoeff Q j₁ j₂).coeff j₃) evalLocal
  have px :
      (pivot f i j₁ j₂ j₃).eval z=
        (twCoeff (∑ e,locC (D.f_coord e)*kerDLocalPoly (BinaryIRSProfile.domain i) (D.y i) e.val)
          j₁ j₂).coeff j₃ := by
    simpa only [evalZLocal,twCoeff,pivot,coeff_map,Polynomial.coe_mapRingHom,Polynomial.coe_evalRingHom] using pivotEq
  have exactOrder : ¬twOrdGE (∑ e,locC (D.f_coord e)*kerDLocalPoly
      (BinaryIRSProfile.domain i) (D.y i) e.val) (D.k i+1) := by
    intro o
    apply pivotLive
    rw [px,o j₁ j₂ (by rw [kd,←tot]; omega),coeff_zero]
  refine ⟨D,p.map (evalRingHom z),c.map (evalRingHom z),b.map (evalRingHom z),df,yd,sd,?_,kd.trans hk,shape,exactOrder⟩
  rw [yd,←seedSection_specialize (u₀:=u₀) (u₁:=u₁) (q:=q)]
  exact off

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
structure NativeAt {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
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
  forcedFits : ∀ i,D.k i=3 → i∈D.Az
  fullFits : ∀ i,i∈D.Az ↔ D.P.eval (BinaryIRSProfile.domain i)=D.y i

private theorem fibre_swap {F : Type*} [Field F] (g : BiPoly (Polynomial F)) (x z : F) :
    (evalXAt g x).map (evalRingHom z)=(evalZBiPoly g z).map (evalRingHom x) := by
  apply Polynomial.ext_iff.mpr
  intro j
  simpa only [evalXAt,evalZBiPoly,Polynomial.coeff_map,Polynomial.coe_mapRingHom,
    Polynomial.coe_evalRingHom,eval_C] using
    (Polynomial.eval_map_apply (p:=g.coeff j) (evalRingHom z) (C x)).symm

private theorem odd_seed_cap {u₀ u₁ : I→K} {q H : ℕ} (f : Model u₀ u₁ q)
    (height : mixed q f.F≤H) (x : K) (j : ℕ) :
    ((evalXAt (f.F.coeff 0) x).coeff j).natDegree≤H := by
  let g := evalXAt (f.F.coeff 0) x
  let b := (f.F.coeff 0).coeff j
  change (g.coeff j).natDegree≤H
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

private theorem slope_seed_cap {u₀ u₁ : I→K} {q H : ℕ} (f : Model u₀ u₁ q)
    (height : mixed q f.F≤H) (x : K) :
    (evalXAt (f.F.coeff 1) x).leadingCoeff.natDegree≤H := by
  let g := evalXAt (f.F.coeff 1) x
  let b := (f.F.coeff 1).coeff g.natDegree
  change g.leadingCoeff.natDegree≤H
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

private theorem roots_union_count (p : I→K[X]) (q : ℕ)
    (h : ∀ i,(p i).natDegree≤55*q) :
    (Finset.univ.biUnion fun i => (p i).roots.toFinset).card≤2097152*(55*q) := by
  classical
  calc
    _ ≤ ∑ i : I,(p i).roots.toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _i : I,55*q := by
      apply Finset.sum_le_sum
      intro i _
      exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (h i))
    _ = _ := by simp [BinaryIRSProfile.card_index,nsmul_eq_mul]

private theorem exact_local_of_pivot {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (lo : 5242874≤f.WF) (hi : f.WF≤5872020)
    (z : K) (P : K[X]) (Az : Finset I)
    (pd : P.natDegree≤wY) (pa : A≤Az.card)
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
    (p : J→F[X]) (z : F) (out : z∉Finset.univ.biUnion (fun i => (p i).roots.toFinset))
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
theorem retained_supply {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2) (f : Model u₀ u₁ q)
    (lo : 5242874≤f.WF) (hi : f.WF≤5872020) (seed : wYZ q f.F≤1902) (ht : mixed q f.F≤55*q)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (pd : ∀ z∈S,(P z).natDegree≤wY)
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
  have βcap (i : I) : (β i).natDegree≤55*q := by
    unfold β
    split_ifs
    · exact leading_seed_cap f ht i
    · exact slope_seed_cap f ht _
  let B₀ := Finset.univ.biUnion fun i => (α i).roots.toFinset
  let B₁ := Finset.univ.biUnion fun i => (β i).roots.toFinset
  have c₀ : B₀.card≤2097152*(55*q) := roots_union_count α q (fun i => pivot_degree f ht i _ _ _)
  have c₁ : B₁.card≤2097152*(55*q) := roots_union_count β q βcap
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
  have size (j : ℕ) : (forbid j).card≤2097152*(55*q) :=
    roots_union_count (test j) q (fun i => odd_seed_cap f ht _ _)
  let main := (B₀∪B₁)∪(B₂∪B₃)
  let E := main∪(forbid 3∪forbid 5)
  refine ⟨E,?_,?_⟩
  · have e := (Finset.card_union_le (B₀∪B₁) (B₂∪B₃)).trans
      (Nat.add_le_add (Finset.card_union_le B₀ B₁) (Finset.card_union_le B₂ B₃))
    change main.card≤_ at e
    have e' : E.card ≤ main.card + (2097152*(55*q) + 2097152*(55*q)) := by
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left
        ((Finset.card_union_le _ _).trans (Nat.add_le_add (size 3) (size 5))) _)
    omega
  intro z hz
  have mem := (Finset.mem_sdiff.mp hz).1
  have outside : z ∉ main∪(forbid 3∪forbid 5) := (Finset.mem_sdiff.mp hz).2
  simp only [Finset.mem_union,not_or] at outside
  have out := outside.1
  have no (j : ℕ) (hj : j=3 ∨ j=5) : z ∉ forbid j := by
    rcases hj with rfl|rfl
    · exact outside.2.1
    · exact outside.2.2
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
    oddStable:=?_,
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
inductive SliceTicket (u₀ u₁ : I→K) (q : ℕ) (S : Finset K)
    (P : K→K[X]) (Az : K→Finset I) (budget : ℕ) : Prop
  | ordinary (Q : BiPoly (Polynomial K)) (degree height : ℕ)
      (nonzero : Q≠0) (deg : Q.natDegree≤degree)
      (seed : ∀ j x,((Q.coeff j).coeff x).natDegree≤height)
      (capture : ∀ z∈S,triEval Q z (P z)=0)
      (paid : max (height:ℚ) (arklibBoundPowQ q degree height)≤budget)
  | lineOrder (Q : BiPoly (Polynomial K)) (m degree height weight gap : ℕ)
      (witness : CapWitness)
      (check : Binary6407NativeCaps.allowance m degree weight gap q height budget witness=true)
      (nonzero : Q≠0) (deg : Q.natDegree≤degree)
      (seed : ∀ j x,((Q.coeff j).coeff x).natDegree≤height)
      (spatial : weightedSupportDegree Q wY≤weight)
      (capture : ∀ z∈S,triEval Q z (P z)=0)
      (deficit : ∀ z∈S,(weightedSupportDegree Q wY:ℤ)-
        (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ))+
        (2*(m:ℤ))*((Az z).card-(A:ℤ))≤(gap:ℤ))

theorem SliceTicket.card_le {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    {S : Finset K} {P : K→K[X]} {Az : K→Finset I} {budget : ℕ}
    (t : SliceTicket u₀ u₁ q S P Az budget)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (many : ∀ z∈S,A≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z)) : S.card≤budget := by
  cases t with
  | ordinary Q d T qn qd hs van paid =>
    have qp : 1≤q := by omega
    have h := B6407HybridP64.card_le_of_biPoly_pow u₀ u₁ q qp Q d T qn qd hs S P Az
      deg van many (fun z hz i hi => (agree z hz i).mp hi) bad
    exact (Nat.cast_le (α:=ℚ)).mp (h.trans paid)
  | lineOrder Q m d T W g wit chk qn qd hs qw van dg =>
    exact (Nat.cast_le (α:=ℚ)).mp
      (B6407CapSound.priced_labels u₀ u₁ m d T W g q budget wit hq chk Q qn qw qd hs
        S P Az deg van many agree bad dg)

/-- A representative may choose one equation or several equations covering
subfamilies. The prices, including the explicit exceptions, share one budget. -/
def FamilyPayment (u₀ u₁ : I→K) (q : ℕ) (S : Finset K)
    (P : K→K[X]) (Az : K→Finset I) (budget : ℕ) : Prop :=
  ∃ (E : Finset K) (n : ℕ) (parts : Fin n→Finset K) (cost : Fin n→ℕ),
    (∀ i,parts i⊆S) ∧ S⊆E∪Finset.univ.biUnion parts ∧
      (∀ i,SliceTicket u₀ u₁ q (parts i) P Az (cost i)) ∧ E.card+(∑ i,cost i)≤budget

theorem card_le_of_family_payment {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    {S : Finset K} {P : K→K[X]} {Az : K→Finset I} {budget : ℕ}
    (pay : FamilyPayment u₀ u₁ q S P Az budget)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (many : ∀ z∈S,A≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z)) :
    S.card≤budget := by
  classical
  obtain ⟨E,n,parts,cost,sub,cover,tickets,total⟩ := pay
  have prices : ∀ i,(parts i).card≤cost i := fun i =>
    (tickets i).card_le hq (fun z hz => deg z (sub i hz)) (fun z hz => many z (sub i hz))
      (fun z hz => agree z (sub i hz)) (fun z hz => bad z (sub i hz))
  calc
    _≤(E∪Finset.univ.biUnion parts).card := Finset.card_le_card cover
    _≤E.card+(Finset.univ.biUnion parts).card := Finset.card_union_le _ _
    _≤E.card+(∑ i,(parts i).card) := Nat.add_le_add_left Finset.card_biUnion_le _
    _≤E.card+(∑ i,cost i) := Nat.add_le_add_left (Finset.sum_le_sum (fun i _ => prices i)) _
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
structure ResidualWindow {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Prop where
  lower : 5242874≤f.WF
  upper : f.WF<5872020
  weightCap : f.WF≤5607000
  seed : wYZ q f.F≤1902
  height : mixed q f.F ≤ 41 * q
  charge : B6407LabelAlphabet.charge f<179967

theorem gap_native (D : KerD45Data) :
    G_val D.W_F D.k D.Az=(D.W_F:ℤ)-1048574-(D.a1+3*D.a2+5*D.a3:ℕ)+(D.a0:ℤ) := by
  unfold G_val
  simp only [KerD45Data.a0,KerD45Data.a1,KerD45Data.a2,KerD45Data.a3]
  rfl

private theorem weight_from_shell (D : KerD45Data) (few : D.Az.card≤1482999)
    (gap : G_val D.W_F D.k D.Az<62001) :
    D.W_F≤5559571+2*D.n3 := by
  have a := D.a_sum_eq_card
  have b := D.a_le_n.2.2.2
  rw [gap_native] at gap
  push_cast at gap
  omega

private theorem nonnegative_gap (D : KerD45Data) : 0≤G_val D.W_F D.k D.Az := by
  have a := D.a1_3a2_5a3_le
  have lo := D.hWF_lo
  have ww : wY≤D.W_F := by norm_num [wY] at lo ⊢; omega
  have a' := Int.ofNat_le.mpr a
  push_cast [Nat.cast_sub ww] at a'
  rw [gap_native]
  norm_num [wY] at a'
  push_cast
  omega

/-- A genuine single native representative in the low agreement shell. The
ordinary high-agreement ticket handles the case where no such seed exists. -/
structure LowRepresentative {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) : Prop where
  shell : d.D.Az.card≤1482999
  gapLo : 0≤G_val d.D.W_F d.D.k d.D.Az
  gapHi : G_val d.D.W_F d.D.k d.D.Az≤62000
  density : 2*(d.D.W_F:ℤ)-6*wY+2<B6407Density.density d.D.k d.D.Az
  orderCap : ∀ i,d.D.k i≤3
  weightHi : d.D.W_F≤5559571+2*d.D.n3
  n3Cap : d.D.n3≤59988
  degreeHi : d.D.W_F≤5607000

theorem make_low_representative {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (window : ResidualWindow f) (d : NativeAt f z P Az)
    (low : Az.card<1483000) (gap : G_val f.WF f.k Az<62001)
    (dense : 2*(f.WF:ℤ)-6*wY+2<B6407Density.density f.k Az) :
    LowRepresentative d := by
  have low' : d.D.Az.card≤1482999 := by rw [d.fitSet]; omega
  have gp : G_val d.D.W_F d.D.k d.D.Az<62001 := by rw [d.weight,d.orders,d.fitSet]; exact gap
  have dense' : 2*(d.D.W_F:ℤ)-6*wY+2<B6407Density.density d.D.k d.D.Az := by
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
  have n3cap : d.D.n3≤59988 := by
    have a := window.charge
    unfold B6407LabelAlphabet.charge at a
    omega
  have hi := weight_from_shell d.D low' gp
  have degHi : d.D.W_F≤5607000 := d.weight.symm ▸ window.weightCap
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

noncomputable def available {u₀ u₁ : I→K} {q : ℕ} (_f : Model u₀ u₁ q) : ℕ :=
  q*6000000000000000000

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

/-- Construct a genuine whole-family ordinary auxiliary equation with any
native received multiplicity and explicit seed, space and ordinate caps. -/
theorem ordinary_payment_with_degree_cap {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    (W height degree priceDegree cost cap : ℕ) (multiplicity : I→ℕ)
    (span : wY*degree≤W) (seedRoom : q*degree≤height)
    (budget : Fintype.card (OrdRows multiplicity q height)<
      Fintype.card (Columns wY q W height degree))
    (fits : ∀ z∈S,W<∑ i∈Az z,multiplicity i)
    (capDegree : degree≤priceDegree)
    (cert : max (height:ℚ) (arklibBoundPowQ q priceDegree height)≤(cost:ℚ))
    (paid : cost≤cap) : FamilyPayment u₀ u₁ q S P Az cap := by
  classical
  let y := linePow u₀ u₁ q
  have fee : Fintype.card (OrdRows multiplicity q height)+
      (∅ : Finset I).card*(∑ l : Fin 0,(0-l.val))*(2*(height+1)+0*(degree+1)) <
      Fintype.card (Columns wY q W height degree) := by
    simpa only [Finset.card_empty,zero_mul,add_zero] using budget
  obtain ⟨G,Gn,Gd,Gz,Gspace,_,Gord,Gjets⟩ :=
    interpolate (w:=wY) (q:=q) (W:=W) (T:=height) (d:=degree) (s:=0) (H:=0)
      BinaryIRSProfile.domain y (B6407HybridP64.linePow_natDegree_le _ _ _)
      multiplicity (∅ : Finset I) (fun _ => 1) (by simp) (by simp)
      span seedRoom (by simp) (by simp) fee
  have roots (z : K) (hz : z∈S) : triEval G z (P z)=0 := by
    obtain ⟨d⟩ := native z hz
    have pd : (P z).natDegree≤wY := d.message ▸ d.D.hPdeg
    have load := fits z hz
    let mult (i : I) := if i∈Az z then multiplicity i else 0
    have pow (i : I) : (X-C (BinaryIRSProfile.domain i))^(mult i)∣triEval G z (P z) := by
      by_cases h : i∈Az z
      · simp only [mult,ite_eq_left h]
        by_cases ne : triEval G z (P z)=0
        · exact ne.symm ▸ dvd_zero _
        have hAz : i∈d.D.Az :=
          (congrArg (fun S : Finset I => i∈S) d.fitSet).mpr h
        have hP : (P z).eval (BinaryIRSProfile.domain i)=d.D.P.eval (BinaryIRSProfile.domain i) :=
          congrArg (fun p : K[X] => p.eval (BinaryIRSProfile.domain i)) d.message.symm
        have fitEq : (P z).eval (BinaryIRSProfile.domain i)=(y i).eval z :=
          hP.trans (((d.fullFits i).mp hAz).trans ((d.received i).trans (eval_linePow ..).symm))
        exact (le_rootMultiplicity_iff ne).mp (P64LineOrder.le_rootMultiplicity_triEval G
          (BinaryIRSProfile.domain i) z (y i) (P z) _ (Gord i) fitEq ne)
      · simp [mult,h]
    apply B6407MixedRegular.zero_of_root_orders BinaryIRSProfile.domain _ mult pow
    have total : (∑ i,mult i)=∑ i∈Az z,multiplicity i := by
      unfold mult
      rw [←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
    rw [total]
    exact (Gspace z (P z) pd).trans_lt load
  have t : SliceTicket u₀ u₁ q S P Az cost :=
    SliceTicket.ordinary G priceDegree height Gn (Gd.trans capDegree) Gz roots cert
  refine ⟨∅,1,fun _ => S,fun _ => cost,fun _ => le_rfl,?_,fun _ => t,?_⟩
  · intro z hz
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hz⟩)
  · simpa only [Finset.card_empty,zero_add,Fin.sum_univ_one] using paid

theorem ordinary_payment {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (native : ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
    (W height degree cost cap : ℕ) (multiplicity : I→ℕ)
    (span : wY*degree≤W) (seedRoom : q*degree≤height)
    (budget : Fintype.card (OrdRows multiplicity q height)<
      Fintype.card (Columns wY q W height degree))
    (fits : ∀ z∈S,W<∑ i∈Az z,multiplicity i)
    (cert : max (height:ℚ) (arklibBoundPowQ q degree height)≤(cost:ℚ))
    (paid : cost≤cap) : FamilyPayment u₀ u₁ q S P Az cap :=
  ordinary_payment_with_degree_cap f S P Az native W height degree degree cost cap
    multiplicity span seedRoom budget fits le_rfl cert paid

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
structure GeometricRepresentative {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) : Prop where
  gapLo : 0≤G_val d.D.W_F d.D.k d.D.Az
  degreeHi : d.D.W_F≤5607000
  orderCap : ∀ i,d.D.k i≤3

instance {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q} {z : K} {P : K[X]} {Az : Finset I}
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

private theorem combine (n u p r b m c W w : ℕ) (un : u≤n)
    (Q : 4*n+2*p+6*w≤2*u+2*W)
    (pm : p+m+4*w≤W) (pc : p+c+2*w≤W)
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
  have pc : S.p.natDegree+S.M10.natDegree≤D.W_F-2*wY := by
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
      · have deg : S.Q2.natDegree≤max (2*S.M20.natDegree) (S.M21.natDegree+S.M10.natDegree) := by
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
      · have deg : S.P0.natDegree≤max (2*S.R.natDegree+S.M21.natDegree) (4*S.p.natDegree+S.M10.natDegree) := by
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



theorem uniform_weight {D : KerD45Data} (S : KerD45Syzygy D)
    (hP0 : S.P0≠0) (uniform : D.n2=N) : 5505021≤D.W_F := by
  have b := (weight S hP0).1
  rw [uniform] at b
  change 5*2097152+11*1048575≤4*D.W_F+2 at b
  omega


end ProximityPrize.SubmissionBinaryLower.B6407ExactP0Weight
end UnitOfExactP0Weight6407
