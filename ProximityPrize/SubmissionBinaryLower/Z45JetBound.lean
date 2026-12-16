import ProximityPrize.SubmissionBinaryLower.GroupOfZ45Jet
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6445Zero
open Polynomial B6444Field B6444Jet B6430Wall1Hasse2
open scoped BigOperators Classical
noncomputable section
variable {F : Type} [Field F] [CharP F 2]
variable {S : Source F} {η : BF64 →+* F} {p : F[X]}
variable {a b c Zp W : F[X]}
open B6407NativePlace (sum_multiplicities_le_degree sum_multiplicities_eq_degree)

theorem der_order48 (p : F[X]) (x : F) (hp' : p.derivative ≠ 0) :
    p.rootMultiplicity x - 1 ≤ p.derivative.rootMultiplicity x := by
  set k := p.rootMultiplicity x with hk
  by_cases h0 : k = 0
  · omega
  · have hdvd : (Polynomial.X - Polynomial.C x) ^ k ∣ p := hk ▸ pow_rootMultiplicity_dvd p x
    rcases hdvd with ⟨q, hq⟩
    have hpow : (Polynomial.X - Polynomial.C x) ^ k = (Polynomial.X - Polynomial.C x) ^ (k - 1) * (Polynomial.X - Polynomial.C x) := by
      conv_lhs => rw [← Nat.sub_add_cancel (Nat.pos_of_ne_zero h0), pow_succ]
    have hderiv : (Polynomial.X - Polynomial.C x) ^ (k - 1) ∣ p.derivative := by
      rw [hq, derivative_mul, derivative_pow]
      refine dvd_add ?_ ?_
      · refine ⟨C (k : F) * (Polynomial.X - Polynomial.C x).derivative * q, ?_⟩
        ring
      · rw [hpow]
        exact ⟨(Polynomial.X - Polynomial.C x) * q.derivative, by ring⟩
    exact (Polynomial.le_rootMultiplicity_iff hp').mpr hderiv

theorem twice_der47 (P : F[X]) : P.derivative.derivative = 0 := by
  have hddP : P.derivative.derivative = 0 := by
    ext n
    rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative, Polynomial.coeff_zero]
    have hmul : ((n : F) + 1) * ((n : F) + 1 + 1) = 0 := by
      have h2F : (2 : F) = 0 := CharTwo.two_eq_zero
      by_cases hev : n % 2 = 0
      · have : ((n + 2 : ℕ) : F) = 0 := by
          have hdiv : n + 2 = 2 * ((n + 2) / 2) := by omega
          calc ((n + 2 : ℕ) : F) = ((2 * ((n + 2) / 2) : ℕ) : F) := congrArg Nat.cast hdiv
            _ = (2 : F) * (((n + 2) / 2 : ℕ) : F) := by push_cast; rfl
            _ = 0 := by rw [h2F, zero_mul]
        have hrew : (n : F) + 1 + 1 = ((n + 2 : ℕ) : F) := by push_cast; ring
        rw [hrew, this, mul_zero]
      · have : ((n + 1 : ℕ) : F) = 0 := by
          have hdiv : n + 1 = 2 * ((n + 1) / 2) := by omega
          calc ((n + 1 : ℕ) : F) = ((2 * ((n + 1) / 2) : ℕ) : F) := congrArg Nat.cast hdiv
            _ = (2 : F) * (((n + 1) / 2 : ℕ) : F) := by push_cast; rfl
            _ = 0 := by rw [h2F, zero_mul]
        have hrew : (n : F) + 1 = ((n + 1 : ℕ) : F) := by push_cast; ring
        rw [hrew, this, zero_mul]
    calc P.coeff (n + 1 + 1) * (((n + 1 : ℕ) : F) + 1) * ((n : F) + 1)
        = P.coeff (n + 1 + 1) * (((n : F) + 1) * ((n : F) + 1 + 1)) := by push_cast; ring
      _ = 0 := by rw [hmul, mul_zero]
  exact hddP

theorem finish_jet [IsAlgClosed F] (η : BF64 →+* F) (M B J D : F[X]) (μ : F)
    (eq : M=linear η low5+(linear η high5)^(2^7))
    (deg : M.natDegree=2097152) (jn : J≠0) (mn : M≠0) (nn : μ≠0)
    (h : ℕ) (s R : Finset F)
    (triples : Finset F) (dis : Disjoint s triples)
    (bn : B≠0) (derB : D=B.derivative) (hit3 : ∀ x∈triples,16≤ B.rootMultiplicity x)
    (bd : B.natDegree≤ s.card+h)
    (small : s.card+h ≤200000)
    (der : D.derivative=0)
    (id : J=M*D+C μ*B) (zero : ∀ i, i < 7 → hasseD (2^i) J D=0)
    (hit : ∀ x∈R, M.eval x=0 ∧ B.eval x=0 ∧ D.eval x≠0)
    (first : ∀ x∈s, x∉R → B.eval x=0 ∧ D.eval x=0) :
    R.card=0 ∨ R.card+s.card+8*triples.card≤23000+h := by
  by_cases empty : R.card=0
  · omega
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero empty)
  have dn : D≠0 := by intro n;apply (hit _ hx).2.2;rw [n,eval_zero]
  obtain ⟨S,p,g,f,gn,hj,hd,dy⟩ := make_jet η M B J D μ eq deg dn jn mn nn (bd.trans small) id zero
  have joint : Joint S R := by
    intro y hy
    obtain ⟨m,b,d⟩ := hit y hy
    have j : J.eval y=0 := by rw [id,eval_add,eval_mul,eval_mul,m,b,zero_mul,mul_zero,add_zero]
    rw [hd,eval_mul,eval_pow] at d
    have ge := (mul_ne_zero_iff.mp d).1
    have en : S.e.eval y≠0 := by intro n;apply d;rw [n,zero_pow (by decide : (2:ℕ)^7≠0),mul_zero]
    rw [hj,eval_mul,eval_pow] at j
    have j0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp j).resolve_left ge)
    have hs : S.U=M*S.e^(2^7)+S.J^(2^7) := by
      rw [eq,f.ej,f.eu,f.len,show (128:ℕ)=2^7 by decide,add_pow_char_pow _ _ 2,mul_pow]
      linear_combination -((linear η high5)^(2^7)*S.e^(2^7))*CharTwo.two_eq_zero (R:=F[X])
    exact ⟨j0,by rw [hs,eval_add,eval_mul,eval_pow,eval_pow,m,j0,zero_mul,
      zero_pow (by decide : (2:ℕ)^7≠0),add_zero],en⟩
  have gd : g.derivative=0 := by
    have ep : S.e^(2^7)≠0 := by
      intro ez
      exact dn (by rw [hd,ez,mul_zero])
    have pd : (S.e^(2^7)).derivative=0 := by
      rw [derivative_pow]
      have cast : ((2^7:ℕ):F)=0 := by rw [Nat.cast_pow, Nat.cast_ofNat, CharTwo.two_eq_zero, zero_pow (by decide : (7:ℕ)≠0)]
      rw [cast, C_0, zero_mul, zero_mul]
    rw [hd, derivative_mul,pd,mul_zero,add_zero] at der
    exact (mul_eq_zero.mp der).resolve_right ep
  have lost (y : F) (hy : y∈s \ R) : 0< g.rootMultiplicity y := by
    obtain ⟨ins,out⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨b,d⟩ := first y ins out
    have j : J.eval y=0 := by rw [id,eval_add,eval_mul,eval_mul,d,b,mul_zero,mul_zero,add_zero]
    apply (rootMultiplicity_pos gn).mpr
    by_contra ng
    change g.eval y≠0 at ng
    rw [hj,eval_mul,eval_pow] at j
    rw [hd,eval_mul,eval_pow] at d
    have j0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp j).resolve_left ng)
    have e0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp d).resolve_left ng)
    obtain ⟨u,v,w⟩ := f.red
    have t := congrArg (eval y) w
    simp only [eval_add,eval_mul,j0,e0,mul_zero,add_zero,eval_one] at t
    exact zero_ne_one t
  have lost2 (y : F) (hy : y ∈ s \ R) : 2≤ g.rootMultiplicity y := by
    have gv : g.IsRoot y := (rootMultiplicity_pos gn).mp (lost y hy)
    obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr gv
    have qv := congrArg (eval y) gd
    rw [hq,derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,one_mul,
      eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero,eval_zero] at qv
    rw [le_rootMultiplicity_iff gn,_root_.sq,hq]
    exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr qv)
  have highloss (y : F) (hy : y ∈ triples) : 8 ≤ g.rootMultiplicity y := by
    have lowD : 8 ≤ D.rootMultiplicity y := by
      rw [derB]
      have d' := der_order48 B y (by rwa [← derB])
      have zz := hit3 y hy
      omega
    have lowJ : 8 ≤ J.rootMultiplicity y := by
      rw [le_rootMultiplicity_iff jn,id]
      exact dvd_add (dvd_mul_of_dvd_right ((le_rootMultiplicity_iff dn).mp lowD) _)
        (dvd_mul_of_dvd_right ((le_rootMultiplicity_iff bn).mp (by have := hit3 y hy; omega)) _)
    by_contra ng
    have e0 : S.e.eval y=0 := by
      by_contra nz
      have ed : (S.e^(2^7)).rootMultiplicity y = 0 := by
        by_contra! h
        have r := (rootMultiplicity_pos (pow_ne_zero _ f.en)).mp (Nat.pos_of_ne_zero h)
        exact pow_ne_zero _ nz (by simpa only [eval_pow] using (show (S.e^(2^7)).eval y = 0 from r))
      rw [hd,rootMultiplicity_mul (show g*S.e^(2^7)≠0 by rwa [← hd]),ed] at lowD
      omega
    have j0 : S.J.eval y=0 := by
      by_contra nz
      have ed : (S.J^(2^7)).rootMultiplicity y = 0 := by
        by_contra! h
        have r := (rootMultiplicity_pos (pow_ne_zero _ f.jn)).mp (Nat.pos_of_ne_zero h)
        exact pow_ne_zero _ nz (by simpa only [eval_pow] using (show (S.J^(2^7)).eval y = 0 from r))
      rw [hj,rootMultiplicity_mul (show g*S.J^(2^7)≠0 by rwa [← hj]),ed] at lowJ
      omega
    obtain ⟨u,v,w⟩ := f.red
    have t := congrArg (eval y) w
    simp only [eval_add,eval_mul,j0,e0,mul_zero,add_zero,eval_one] at t
    exact zero_ne_one t
  have dis3 : Disjoint (s \ R) triples :=
    Finset.disjoint_left.mpr fun _ hy ht => Finset.disjoint_left.mp dis (Finset.mem_sdiff.mp hy).1 ht
  have total := sum_multiplicities_le_degree g ((s \ R) ∪ triples)
  rw [Finset.sum_union dis3] at total
  have low := (Nat.add_le_add (Finset.sum_le_sum lost2) (Finset.sum_le_sum highloss)).trans total
  rw [Finset.sum_const,smul_eq_mul,Finset.card_sdiff,Finset.sum_const,smul_eq_mul] at low
  have inter := Finset.card_le_card (show R ∩ s ⊆ R from Finset.inter_subset_left)
  have high := finish_joint f joint
  omega

end
end ProximityPrize.SubmissionBinaryLower.B6445Zero

