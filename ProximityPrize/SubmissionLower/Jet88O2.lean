import ProximityPrize.SubmissionLower.Jet88Space
import ProximityPrize.SubmissionLower.Order2_6978UpperSubst

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 20000
set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false

namespace Koala6978.Order2Upper.Cross124
open Koala6971.Order2
noncomputable section
open K1 (K)
open K1_14 (L FX Seeds Equation Jet atX liftPoly jetAt)
open K1_14_2_2_2_1 (jetDegree seedDegree jetDegree_le seedDegree_le)
open Research6966.NonlinearMarkRows (evaluate)
open Research6966.NonlinearMarkDegrees (cap)
open Research6969 Research6969.Jet88
open scoped Polynomial BigOperators Differential
attribute [local instance] Research6966.GenericPhysicalCentre.physical Research6966.GenericPhysicalCentre.seeds

/-- Differentiate the linear equation while leaving the first derivative
as an independent variable. The second Hasse derivative has denominator
twice the leading coefficient. -/
def top (G:Jet) : Word FX :=
  -(plane (eqDX (G.coeff 0)) +
    zz FX * (plane (G.coeff 0).derivative + plane (eqDX (G.coeff 1))) +
    zz FX ^ 2 * plane (G.coeff 1).derivative)

def den2 (G:Jet) : Word FX := 2 * plane (G.coeff 1)

def cross (G : Jet) (k : ℕ) (P : Jet2) : Word FX :=
  ∑ e ∈ P.support,
    plane (Polynomial.C (P.coeff e)) * yy FX ^ e 0 * zz FX ^ e 1 *
      top G ^ e 2 * den2 G ^ (k - e 2)

private theorem image {R:Type} [CommRing R] (G:Jet) (k:ℕ) (P:Jet2)
    (ρ:Word FX →+* R) (σ:Jet2 →+* R)
    (hc:∀ c:Seeds, ρ (plane (Polynomial.C c)) = σ (MvPolynomial.C c))
    (hy:ρ (yy FX) = σ (MvPolynomial.X 0))
    (hz:ρ (zz FX) = σ (MvPolynomial.X 1))
    (ht:ρ (top G) = ρ (den2 G) * σ (MvPolynomial.X 2))
    (hs:∀ e∈P.support,e 2 ≤ k) :
    ρ (cross G k P) = ρ (den2 G) ^ k * σ P := by
  rw [cross,map_sum]
  conv_rhs => rw [P.as_sum,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro e he
  rw [MvPolynomial.monomial_eq,Finsupp.prod_fintype _ _ (by intro j; simp),
      Fin.prod_univ_three]
  simp only [map_mul,map_pow,hc,hy,hz,ht,mul_pow]
  calc
    _ = (ρ (den2 G) ^ e 2 * ρ (den2 G) ^ (k-e 2)) *
        (σ (MvPolynomial.C (P.coeff e)) *
        (σ (MvPolynomial.X 0) ^ e 0 * (σ (MvPolynomial.X 1) ^ e 1 * σ (MvPolynomial.X 2) ^ e 2))) := by ring
    _ = _ := by rw [←pow_add,Nat.add_sub_of_le (hs e he), mul_assoc (σ (MvPolynomial.X 0) ^ e 0)]

private def formal (G:Jet) : Word FX →+* K0 :=
  (Polynomial.eval₂RingHom (algebraMap Equation K0) (y1Star G)).comp space.symm.toRingHom

private theorem formal_plane (G:Jet) (P:Equation) :
    formal G (plane P)=algebraMap Equation K0 P := by
  simp [formal,plane,space,OdeEmbedding.poly]

private theorem formal_z (G:Jet) : formal G (zz FX) = y1Star G := by
  simp [formal,zz,dz,space]

private theorem formal_y (G:Jet) : formal G (yy FX) = algebraMap Equation K0 Polynomial.X := by
  simp [formal,yy,dy,space]

private theorem formal_top (G:Jet) (hn:G.coeff 1≠0) :
    formal G (top G) = formal G (den2 G)*y2Star G := by
  have he : algebraMap Equation K0 (G.coeff 1) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Equation K0)).mpr hn
  rw [y2Star_eq_div G hn]
  simp only [top,den2,map_neg,map_add,map_mul,map_pow,map_ofNat,formal_z,formal_plane,P2,y1Star,map_sub]
  field_simp [he,two_ne_zero_K0]
  ring

theorem avoids (G:Jet) (k:ℕ) (P:Jet2) (hn:G.coeff 1≠0)
    (hs:∀ e∈P.support,e 2 ≤ k) (esc:substEval2 G P≠0) :
    ¬ cylinder (G.coeff 1) (-G.coeff 0) ∣ cross G k P := by
  have hz0:formal G (cylinder (G.coeff 1) (-G.coeff 0)) = 0 := by
    have he : algebraMap Equation K0 (G.coeff 1) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective Equation K0)).mpr hn
    simp only [cylinder,map_sub,map_mul,formal_plane,formal_z,map_neg,y1Star]
    field_simp [he]
    ring
  have a : formal G (den2 G) ≠ 0 := by
    rw [den2,map_mul,map_ofNat,formal_plane]
    exact mul_ne_zero two_ne_zero_K0 ((map_ne_zero_iff _ (IsFractionRing.injective Equation K0)).mpr hn)
  have he := image G k P (formal G) (substEval2 G)
    (fun c => by simp [substEval2,formal_plane])
    (by simp [substEval2,formal_y]) (by simp [substEval2,formal_z])
    (by simpa [substEval2] using formal_top G hn) hs
  intro d
  have h := map_dvd (formal G) d
  rw [hz0,zero_dvd_iff,he] at h
  exact mul_ne_zero (pow_ne_zero _ a) esc h
private theorem total_cap {u:ℕ} {Q:Equation} (caps:∀ i,(Q.coeff i).totalDegree≤u) :
    cap (fun _=>1) u Q := by
  intro i
  apply MvPolynomial.mem_restrictWeightAtMost.mpr
  intro m hm
  have d: m.degree≤u := (MvPolynomial.le_totalDegree hm).trans (caps i)
  simpa [Finsupp.weight_apply,Finsupp.degree_apply,Finsupp.sum] using d

private theorem eqDX_natDegree_le (E : Equation) : (eqDX E).natDegree ≤ E.natDegree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr; intro k hk
  rw [eqDX_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hk, map_zero]

private theorem eqDX_seedDegree_le (E : Equation) (s : ℕ)
    (hE : ∀ k, (E.coeff k).totalDegree ≤ s) (k : ℕ) :
    ((eqDX E).coeff k).totalDegree ≤ s := by
  rw [eqDX_coeff]; apply Finset.sup_le; intro m hm
  have hmem : m ∈ (E.coeff k).support := by
    by_contra hnot
    exact MvPolynomial.mem_support_iff.mp hm (by
      rw [Research6966.GenericPhysicalCentre.deriv_coeff, MvPolynomial.notMem_support_iff.mp hnot, map_zero])
  exact (MvPolynomial.le_totalDegree hmem).trans (hE k)

private theorem deriv_seedDegree_le (E : Equation) (s : ℕ)
    (hE : ∀ k, (E.coeff k).totalDegree ≤ s) (k : ℕ) :
    (E.derivative.coeff k).totalDegree ≤ s := by
  rw [Polynomial.coeff_derivative]; apply Finset.sup_le; intro m hm
  have hmem : m ∈ (E.coeff (k + 1)).support := by
    by_contra hnot
    exact MvPolynomial.mem_support_iff.mp hm (by
      rw [show ((k : Seeds) + 1) = MvPolynomial.C ((k : FX) + 1) from by simp,
        mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.notMem_support_iff.mp hnot, mul_zero])
  exact (MvPolynomial.le_totalDegree hmem).trans (hE (k + 1))

/-- Total derivative of `evaluate (label z) (atX S) E` in `FX`. -/
private theorem deriv_evaluate_label (z : K) (S : Polynomial K) (E : Equation) :
    Differential.deriv (evaluate (NativeSurfaceCount.label z) (atX S) E) =
      evaluate (NativeSurfaceCount.label z) (atX S) (eqDX E) +
      evaluate (NativeSurfaceCount.label z) (atX S) E.derivative * atX S.derivative := by
  have hdx : Differential.deriv (atX S) = atX S.derivative := by
    rw [atX, Research6966.GenericPhysicalCentre.physical_poly]; simp [atX, liftPoly]
  have hseed_deriv (s : Seeds) :
      Differential.deriv (MvPolynomial.eval (NativeSurfaceCount.label z) s) =
        MvPolynomial.eval (NativeSurfaceCount.label z) (Differential.deriv s) :=
    Research6966.GenericPhysicalCentre.deriv_eval (NativeSurfaceCount.label z)
      (NativeSurfaceCount.label_fixed z) s
  induction E using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [map_add, (eqDX).map_add, hP, hQ]; ring
  | monomial k s =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
    have hC : evaluate (NativeSurfaceCount.label z) (atX S) (Polynomial.C s) =
        MvPolynomial.eval (NativeSurfaceCount.label z) s := by simp [evaluate]
    have hX : evaluate (NativeSurfaceCount.label z) (atX S) Polynomial.X = atX S := by
      simp [evaluate]
    have hpow : ∀ n : ℕ, Differential.deriv ((atX S) ^ n) =
        (n : FX) * (atX S) ^ (n - 1) * atX S.derivative := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, fx_deriv_mul, ih, hdx]
        cases n with
        | zero => simp
        | succ m => simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; rw [pow_succ]; ring
    have heqDX : eqDX (Polynomial.C s * Polynomial.X ^ k) =
        Polynomial.C (Differential.deriv s) * Polynomial.X ^ k := by
      rw [eqDX.leibniz, eqDX.map_pow]
      have hX0 : eqDX Polynomial.X = 0 := polyCoeffDeriv_X _
      have hC' : eqDX (Polynomial.C s) = Polynomial.C (Differential.deriv s) := polyCoeffDeriv_C _ s
      rw [hX0, hC', mul_zero, mul_zero, zero_add, mul_comm]
    have hder : (Polynomial.C s * Polynomial.X ^ k).derivative =
        Polynomial.C s * ((k : Equation) * Polynomial.X ^ (k - 1)) := by
      rw [Polynomial.derivative_C_mul_X_pow]
      cases k with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel, map_mul,
          Polynomial.C_eq_natCast]
        push_cast; ring
    rw [heqDX, hder]
    rw [map_mul (evaluate _ _), map_pow (evaluate _ _), map_mul (evaluate _ _),
      map_mul (evaluate _ _), map_pow (evaluate _ _), hC, hX, fx_deriv_mul, hseed_deriv, hpow]
    have hC' : evaluate (NativeSurfaceCount.label z) (atX S) (Polynomial.C (Differential.deriv s)) =
        MvPolynomial.eval (NativeSurfaceCount.label z) (Differential.deriv s) := by simp [evaluate]
    rw [hC', map_natCast]; ring


private theorem node_top {G:Jet} (slope:G.natDegree=1) (z:K) (S:Polynomial K)
    (root:jetAt G z S=0) :
    MvPolynomial.eval (node88 (NativeSurfaceCount.label z) (atX S)) (top G) =
      MvPolynomial.eval (node88 (NativeSurfaceCount.label z) (atX S)) (den2 G) * atX (hasse2 S) := by
  let ev := evaluate (NativeSurfaceCount.label z) (atX S)
  have hlaw : ev (G.coeff 1) * atX S.derivative = -ev (G.coeff 0) := by
    simpa [ev, Lower6960.Prefix6969Rescue.denominator, Lower6960.Prefix6969Rescue.numerator,
      NativeLostCurve.seed, NativeSurfaceCount.label] using Lower6960.Prefix6969Rescue.graph_law slope root
  have hdx : Differential.deriv (atX S) = atX S.derivative := by
    rw [atX, Research6966.GenericPhysicalCentre.physical_poly]; simp [atX, liftPoly]
  have h2y2 : Differential.deriv (atX S.derivative) = 2 * atX (hasse2 S) := by
    have h1 : Differential.deriv (atX S.derivative) = atX S.derivative.derivative := by
      rw [atX, Research6966.GenericPhysicalCentre.physical_poly]; simp [atX, liftPoly]
    rw [h1, ← two_mul_hasse2 S, atX, liftPoly, Polynomial.map_mul, Polynomial.map_ofNat,
      map_mul, map_ofNat]; rfl
  have hdiff := congrArg (Differential.deriv (R := FX)) hlaw
  unfold ev at hdiff
  rw [map_neg,fx_deriv_mul,deriv_evaluate_label,deriv_evaluate_label,h2y2] at hdiff
  simp only [top,den2,map_neg,map_add,map_mul,map_pow,map_ofNat,plane_eval,zz,dz,
    MvPolynomial.eval_X,node88,Option.elim_none,hdx]
  linear_combination -hdiff

theorem node {G:Jet} (slope:G.natDegree=1) (z:K) (S:Polynomial K)
    (root:jetAt G z S=0) (k:ℕ) (P:Jet2) (hs:∀ e∈P.support,e 2 ≤ k) :
    MvPolynomial.eval (node88 (NativeSurfaceCount.label z) (atX S)) (cross G k P) =
    MvPolynomial.eval (node88 (NativeSurfaceCount.label z) (atX S)) (den2 G) ^ k * evalJet2 z S P := by
  have hdx : Differential.deriv (atX S) = atX S.derivative := by
    rw [atX, Research6966.GenericPhysicalCentre.physical_poly]; simp [atX, liftPoly]
  refine image G k P _ _ ?_ ?_ ?_ ?_ hs
  · intro c;rw [plane_eval];simp [evaluate,evalJet2]
  · simp [yy,dy,node88,evalJet2]
  · simp [zz,dz,node88,evalJet2,hdx]
  · simpa [evalJet2] using node_top slope z S root

private theorem stretch {U:Word FX} {z z' y y' u u':ℕ} (h:U∈box FX z y u)
    (l:z≤z') (m:y≤y') (n:u≤u') : U∈box FX z' y' u' := by
  obtain ⟨a,b,c⟩:=mem_box.mp h
  exact mem_box.mpr ⟨a.trans l,b.trans m,c.trans n⟩

private theorem powers {U:Word FX} {z y u:ℕ} (h:U∈box FX z y u) (n:ℕ) :
    U^n∈box FX (n*z) (n*y) (n*u) := by
  have f {w:Coord→ℕ} {a:ℕ} (g:U.weightedTotalDegree w≤a) : (U^n).weightedTotalDegree w≤n*a := by
    have := MvPolynomial.pow_mem_restrictWeightAtMost (mem_bag.mpr g) n
    simpa only [smul_eq_mul] using mem_bag.mp this
  obtain ⟨a,b,c⟩:=mem_box.mp h
  exact mem_box.mpr ⟨f a,f b,f c⟩

private theorem zbox : zz FX ∈ box FX 1 1 0 :=
  mem_box.mpr ⟨mem_bag.mp (MvPolynomial.X_mem_restrictWeightAtMost _ _ (le_refl _)),
    mem_bag.mp (MvPolynomial.X_mem_restrictWeightAtMost _ _ (le_refl _)),
    mem_bag.mp (MvPolynomial.X_mem_restrictWeightAtMost _ _ (le_refl _))⟩

private theorem ybox : yy FX ∈ box FX 0 1 0 :=
  mem_box.mpr ⟨mem_bag.mp (MvPolynomial.X_mem_restrictWeightAtMost _ _ (le_refl _)),
    mem_bag.mp (MvPolynomial.X_mem_restrictWeightAtMost _ _ (le_refl _)),
    mem_bag.mp (MvPolynomial.X_mem_restrictWeightAtMost _ _ (le_refl _))⟩

private theorem fit_turn {G:Jet} {a s:ℕ} (ha:2≤a) (hj:jetDegree G≤a) (hs:seedDegree G≤s) :
    top G∈box FX 2 a s ∧ den2 G∈box FX 0 (a-1) s := by
  have p := (jetDegree_le G a).mp hj
  have q := (seedDegree_le G s).mp hs
  have l : (G.coeff 0).natDegree ≤ a :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
      by_contra hb; have := p 0 k hb; omega
  have m : (G.coeff 1).natDegree ≤ a-1 :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
      by_contra hb; have := p 1 k hb; omega
  have l' : (G.coeff 0).derivative.natDegree ≤ a-1 :=
    (Polynomial.natDegree_derivative_le _).trans (by omega)
  have m' : (G.coeff 1).derivative.natDegree ≤ a-2 :=
    (Polynomial.natDegree_derivative_le _).trans (by omega)
  have h0 := plane_cap ((eqDX_natDegree_le _).trans l) (total_cap (eqDX_seedDegree_le _ _ (q 0)))
  have h1 := plane_cap ((eqDX_natDegree_le _).trans m) (total_cap (eqDX_seedDegree_le _ _ (q 1)))
  have h2 := plane_cap l' (total_cap (deriv_seedDegree_le _ _ (q 0)))
  have h3 := plane_cap m' (total_cap (deriv_seedDegree_le _ _ (q 1)))
  constructor
  · apply Submodule.neg_mem
    apply Submodule.add_mem
    · apply Submodule.add_mem
      · exact stretch h0 (by decide) le_rfl le_rfl
      · exact stretch (box_mul zbox (Submodule.add_mem _ h2 h1)) (by decide) (by omega) (by omega)
    · exact stretch (box_mul (powers zbox 2) h3) (by decide) (by omega) (by omega)
  · have h := plane_cap m (total_cap (q 1))
    rw [den2,two_mul];exact Submodule.add_mem _ h h

theorem bound {G:Jet} {a s B J U:ℕ} {P:Jet2} (ha:2≤a) (hj:jetDegree G≤a) (hs:seedDegree G≤s)
    (hp:∀e∈P.support,grade2 e≤B ∧ jetOrder2 e≤J ∧ (P.coeff e).totalDegree≤U) :
    cross G (J/2) P ∈ box FX J (B+(J/2)*(a-1)) (U+(J/2)*s) := by
  obtain ⟨ht,hd⟩:=fit_turn ha hj hs
  apply Submodule.sum_mem
  intro e he
  obtain ⟨g,i,d⟩:=hp e he
  unfold grade2 at g;unfold jetOrder2 at i
  have hc : plane (Polynomial.C (P.coeff e)) ∈ box FX 0 0 U := by
    refine plane_cap (by simp) (total_cap ?_)
    intro k
    by_cases hk:k=0
    · simpa [hk] using d
    · simp [Polynomial.coeff_C,hk]
  have h:=box_mul (box_mul (box_mul (box_mul hc (powers ybox (e 0))) (powers zbox (e 1)))
    (powers ht (e 2))) (powers hd (J/2-e 2))
  refine stretch h (by omega) ?_ ?_
  · have x: e 2 * a + (J/2-e 2)*(a-1) = e 2 + J/2*(a-1) := by
      rw [show e 2 * a = e 2 + e 2*(a-1) by rw [Nat.add_comm,← Nat.mul_succ, show (a-1).succ = a by omega]]
      rw [Nat.add_assoc,← Nat.add_mul,Nat.add_sub_of_le (by omega)]
    omega
  · have h' : e 2*s+(J/2-e 2)*s=J/2*s := by rw [←Nat.add_mul,Nat.add_sub_of_le (by omega)]
    omega
end
end Koala6978.Order2Upper.Cross124
