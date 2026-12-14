import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Order2JacobianEscape
import ProximityPrize.SubmissionLower.R6960RescueSourceReceipt2

namespace Koala6980.Filtration
noncomputable section
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 20000
set_option maxSynthPendingDepth 20
set_option backward.isDefEq.respectTransparency false
open Finset Module
open K1 (I K p)
open K1_14 (L FX Seeds Equation Jet triangle)
open K1_14_1 (PoleData CRTLift SeedPoly)
open K1_14_2_2_2_1 (jetDegree seedDegree jetDegree_le seedDegree_le jetDegree_mul seedDegree_mul)
open Koala6971.Order2
open scoped Polynomial BigOperators Differential
attribute [local instance] Research6966.GenericPhysicalCentre.physical Research6966.GenericPhysicalCentre.seeds

def Van (G : Jet) (n : ℕ) (P : Jet2) : Prop :=
  ∀ r0 r1, r0 + r1 < n → substEval2 G ((jet2DZ 0)^[r0] ((jet2DZ 1)^[r1] P)) = 0

theorem step {G : Jet} (hJ : jacDet G ≠ 0) {P : Jet2} {k : ℕ} (hall : Van G (k+1) P) :
    Van G k (MvPolynomial.pderiv 1 P) ∧ Van G k (MvPolynomial.pderiv 2 P) := by
  have hpd_vanish (r0 r1 : ℕ) (hr : r0 + r1 < k) :
      substEval2 G ((jet2DZ 0)^[r0] ((jet2DZ 1)^[r1] (MvPolynomial.pderiv 1 P))) = 0 ∧
      substEval2 G ((jet2DZ 0)^[r0] ((jet2DZ 1)^[r1] (MvPolynomial.pderiv 2 P))) = 0 := by
    let Q := (jet2DZ 0)^[r0] ((jet2DZ 1)^[r1] P)
    have hcomm : ∀ (j : Fin 3),
        (jet2DZ 0)^[r0] ((jet2DZ 1)^[r1] (MvPolynomial.pderiv j P)) = MvPolynomial.pderiv j Q := by
      intro j
      have hstep : ∀ (i : Fin 2) (n : ℕ) (R : Jet2),
          (jet2DZ i)^[n] (MvPolynomial.pderiv j R) = MvPolynomial.pderiv j ((jet2DZ i)^[n] R) := by
        intro i n
        induction n with
        | zero => intro _; rfl
        | succ n ihn => intro R; rw [Function.iterate_succ_apply', ihn, jet2DZ_comm_pderiv, Function.iterate_succ_apply']
      rw [hstep 1 r1, hstep 0 r0]
    rw [hcomm 1, hcomm 2]
    have hQ0 : substEval2 G Q = 0 := hall r0 r1 (by omega)
    have hQ_d0 : substEval2 G (jet2DZ 0 Q) = 0 := by
      have := hall (r0 + 1) r1 (by omega)
      rwa [Function.iterate_succ_apply'] at this
    have hQ_d1 : substEval2 G (jet2DZ 1 Q) = 0 := by
      have hcomm01 : ∀ (n : ℕ) (R : Jet2), jet2DZ 1 ((jet2DZ 0)^[n] R) = (jet2DZ 0)^[n] (jet2DZ 1 R) := by
        intro n
        induction n with
        | zero => intro _; rfl
        | succ n ihn =>
          intro R
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ihn]
          apply MvPolynomial.ext; intro e
          rw [coeff_jet2DZ, coeff_jet2DZ, coeff_jet2DZ, coeff_jet2DZ, MvPolynomial.pderiv_comm]
      have := hall r0 (r1 + 1) (by omega)
      rw [Function.iterate_succ_apply', ← hcomm01 r0] at this
      exact this
    have heq0 := dZ_substEval2 G 0 Q
    have heq1 := dZ_substEval2 G 1 Q
    rw [hQ0, (dZ 0).map_zero, hQ_d0, zero_add] at heq0
    rw [hQ0, (dZ 1).map_zero, hQ_d1, zero_add] at heq1
    set A := substEval2 G (MvPolynomial.pderiv 1 Q)
    set B := substEval2 G (MvPolynomial.pderiv 2 Q)
    have hA : jacDet G * A = 0 := by
      unfold jacDet
      linear_combination -dZ 1 (y2Star G) * heq0 + dZ 0 (y2Star G) * heq1
    have hB : jacDet G * B = 0 := by
      unfold jacDet
      linear_combination dZ 1 (y1Star G) * heq0 - dZ 0 (y1Star G) * heq1
    exact ⟨(mul_eq_zero.mp hA).resolve_left hJ, (mul_eq_zero.mp hB).resolve_left hJ⟩
  exact ⟨fun a b h => (hpd_vanish a b (by omega)).1, fun a b h => (hpd_vanish a b (by omega)).2⟩

open Polynomial
def starMap (G : Jet) : Jet →+* K0 := eval₂RingHom (algebraMap Equation K0) (y1Star G)

theorem line_dvd {R F : Type} [CommRing R] [IsDomain R] [Field F] {G P : Polynomial R} (φ : Polynomial R →+* F) (zero : φ G = 0) (inj : ∀ b, φ (C b) = 0 → b = 0) (pr : Prime G) (g : G.natDegree = 1) (root : φ P = 0) :
    G ∣ P := by
  let u := G.coeff 1
  have un : u ≠ 0 := by change G.coeff 1 ≠ 0; rw [← g];exact leadingCoeff_ne_zero.mpr pr.ne_zero
  have clean : ¬ G ∣ C u := by
    intro h
    have le := natDegree_le_of_dvd h (C_ne_zero.mpr un)
    rw [natDegree_C,g] at le;omega
  have gen : ∀ Q : Polynomial R, ∃ n : ℕ, ∃ a : R, G ∣ C u ^ n * Q - C a := by
    intro Q
    induction Q using Polynomial.induction_on' with
    | monomial n b =>
      refine ⟨n,b * (-G.coeff 0)^n, ?_⟩
      have hd : G ∣ C u * Polynomial.X - C (-G.coeff 0) := by
        rw [map_neg,sub_neg_eq_add]
        unfold u;rw [← eq_X_add_C_of_natDegree_le_one (p:=G) g.le]
      rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow]
      have dd := dvd_mul_of_dvd_right (hd.trans (sub_dvd_pow_sub_pow _ _ n)) (C b)
      convert! dd using 1
      ring
    | add Q S hQ hR =>
      obtain ⟨m,a,ha⟩ := hQ
      obtain ⟨n,b,hb⟩ := hR
      refine ⟨m+n,u^n*a+u^m*b,?_⟩
      rw [map_add,map_mul,map_mul,map_pow,map_pow,pow_add]
      convert! dvd_add (dvd_mul_of_dvd_right ha (C u^n)) (dvd_mul_of_dvd_right hb (C u^m)) using 1
      ring
  obtain ⟨n,b,hb⟩ := gen P
  have h := map_dvd φ hb
  rw [zero,zero_dvd_iff,map_sub,map_mul,root,mul_zero,zero_sub,neg_eq_zero] at h
  have bz : b = 0 := inj b h
  rw [bz,map_zero,sub_zero] at hb
  exact (pr.dvd_or_dvd hb).resolve_left fun e => clean (pr.dvd_of_dvd_pow e)

theorem star_dvd {G P : Jet} (pr : Prime G) (g : G.natDegree = 1) (root : starMap G P = 0) :
    G ∣ P := by
  let u := G.coeff 1
  have un : u ≠ 0 := by change G.coeff 1 ≠ 0; rw [← g];exact leadingCoeff_ne_zero.mpr pr.ne_zero
  have gz : starMap G G = 0 := by
    rw [congrArg (starMap G) (eq_X_add_C_of_natDegree_le_one (p:=G) g.le)]
    have nu := (map_ne_zero_iff (algebraMap Equation K0) (IsFractionRing.injective Equation K0)).mpr un
    rw [map_add,map_mul]
    simp only [starMap,coe_eval₂RingHom,eval₂_C,eval₂_X,y1Star]
    rw [mul_div_cancel₀ _ nu,neg_add_cancel]
  apply line_dvd (starMap G) gz _ pr g root
  intro b hb
  apply IsFractionRing.injective Equation K0
  simpa only [starMap,coe_eval₂RingHom,eval₂_C,map_zero] using hb

theorem peel_dvd {G P : Jet} {k : ℕ} (pr : Prime G) (g : G.natDegree = 1)
    (hp : k < p) (v : G^k ∣ P) (d : G^k ∣ derivative P) (r : starMap G P = 0) :
    G^(k+1) ∣ P := by
  by_cases z : k = 0
  · simpa [z] using star_dvd pr g r
  obtain ⟨q,rfl⟩ := v
  rw [derivative_mul,derivative_pow] at d
  have rem := (dvd_add_left (dvd_mul_right (G^k) (derivative q))).mp d
  have de : derivative G = C (G.coeff 1) := by
    rw [congrArg (derivative (R:=Equation)) (eq_X_add_C_of_natDegree_le_one g.le)]
    simp
  rw [de] at rem
  have hq : G ∣ C (k : Equation) * C (G.coeff 1) * q := by
    apply (mul_dvd_mul_iff_left (pow_ne_zero (k-1) pr.ne_zero)).mp
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
    convert! rem using 1
    ring
  have nc (x : Equation) (nx : x ≠ 0) : ¬ G ∣ C x := by
    intro h
    have l := natDegree_le_of_dvd h (C_ne_zero.mpr nx)
    rw [g,natDegree_C] at l;omega
  haveI : CharP FX p := charP_FX
  have kn : (k : Equation) ≠ 0 := by
    intro h
    have ht := (CharP.cast_eq_zero_iff Equation p k).mp h
    have := Nat.le_of_dvd (by omega : 0 < k) ht;omega
  have gn : G.coeff 1 ≠ 0 := by rw [← g];exact leadingCoeff_ne_zero.mpr pr.ne_zero
  have y := (pr.dvd_or_dvd hq).resolve_left fun hd => (pr.dvd_or_dvd hd).elim (nc _ kn) (nc _ gn)
  rw [pow_succ]
  exact mul_dvd_mul_left _ y
end
end Koala6980.Filtration
