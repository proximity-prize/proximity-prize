import ProximityPrize.SubmissionLower.LiftDegree7049

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

namespace Koala7049.Lift

open MvPolynomial Finset
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000 jetPoint)
open Koala7000.Bezout3Cap (DimLE4 pointKer4)
open Koala7014.Bezout4Cap
open Koala7044.Five
open Koala7044.Seed
open scoped Classical BigOperators ENat

noncomputable section

local instance ringLiftLength7049 : CommRing Poly5 := inferInstance


open Koala6978.Jet4.AlgGeo
open IsLocalRing

theorem small_cast (B:Ideal Jets5) [B.IsPrime] {n:ℕ}
    (hn:0 < n) (hlt:n < p7000): (n:Jets5) ∉ B:=by
  let ρ:= (Ideal.Quotient.mk B).comp (C:BaseField →+* Jets5)
  intro h
  have he:ρ (n:BaseField) = ρ 0:=by
    rw [map_zero,map_natCast]
    simpa only [map_natCast] using
      (show Ideal.Quotient.mk B (n:Jets5) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr h)
  exact (not_le_of_gt hlt) (Nat.le_of_dvd hn
    ((CharP.cast_eq_zero_iff BaseField p7000 n).mp (ρ.injective he)))

/-- At an invariant ideal any direction transverse to its radical forces
a chain of at least p strict steps. The induction uses only orders below p. -/
private theorem stable_length {I B:Ideal Jets5} (hb:B.IsPrime) (hle:I ≤ B)
    (D:Derivation BaseField Jets5 Jets5) (stable: ∀ y ∈ I,D y ∈ I)
    {x:Jets5} (hx:x ∈ B) (hd:D x ∉ B) :
    (p7000:ℕ∞) ≤ @cycleLength _ _ I B hb:=by
  let L:=Localization.AtPrime B
  let j:=algebraMap Jets5 L
  let J:=I.map j
  let m:=maximalIdeal L
  let «Y» :=Ideal.span {j x}
  have out (n:ℕ) (hn:n < p7000): ∀ s ∉ B,s * x ^ n ∉ I:=by
    induction n with
    | zero =>
      intro s hs
      rw [pow_zero,mul_one]
      exact fun h => hs (hle h)
    | succ n ih =>
      intro s hs h
      let t:=s * ((n+1:ℕ):Jets5) * D x + x * D s
      have ht:t ∉ B:=by
        intro htB
        have hh:s * ((n+1:ℕ):Jets5) * D x ∈ B:=
          (B.add_mem_iff_left (B.mul_mem_right (D s) hx)).mp htB
        have hh' := (hb.mem_or_mem hh).resolve_right hd
        exact small_cast B (Nat.succ_pos n) hn ((hb.mem_or_mem hh').resolve_left hs)
      apply ih (Nat.lt_of_succ_lt hn) t ht
      have eq:D (s * x ^ (n+1)) = t * x ^ n:=by
        rw [D.leibniz,D.leibniz_pow]
        simp only [smul_eq_mul,nsmul_eq_mul,Nat.add_sub_cancel,pow_succ x n,t]
        ring
      rw [← eq]
      exact stable _ h
  have hno (n:ℕ) (hn:n < p7000): ¬ «Y» ^ n ≤ J:=by
    intro h
    have hmem:j (x^n) ∈ I.map j:=by
      rw [map_pow]
      exact h (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self (j x)) n)
    obtain ⟨s,hs,hprod⟩:= (IsLocalization.algebraMap_mem_map_algebraMap_iff
      B.primeCompl L I (x^n)).mp hmem
    exact out n hn s hs hprod
  have hYm: «Y» ≤ m:= (Ideal.span_singleton_le_iff_mem _).mpr
    ((IsLocalization.AtPrime.to_map_mem_maximal_iff L B _).mpr hx)
  have step (n:ℕ) (hn:n < p7000):J ⊔ «Y» ^ (n+1) < J ⊔ «Y» ^ n:=by
    refine lt_of_le_of_ne (sup_le_sup le_rfl (Ideal.pow_le_pow_right (Nat.le_succ n))) ?_
    intro he
    apply hno n hn
    apply Submodule.le_of_le_smul_of_le_jacobson_bot (R:=L) (M:=L) (I:=m) (IsNoetherian.noetherian («Y» ^ n))
    · exact (IsLocalRing.jacobson_eq_maximalIdeal (R:=L) (⊥ : Ideal L) (show (⊥:Ideal L) ≠ ⊤ from bot_ne_top)).ge
    · change «Y» ^ n ≤ J ⊔ m • «Y» ^ n
      rw [smul_eq_mul]
      have h' : «Y» ^ n ≤ J ⊔ «Y» ^ (n+1):=by rw [he]; exact le_sup_right
      rw [pow_succ'] at h'
      exact h'.trans (sup_le_sup le_rfl (Ideal.mul_mono hYm le_rfl))
  have chain (n:ℕ) (hn:n ≤ p7000): (n:ℕ∞) ≤ Order.coheight (J ⊔ «Y» ^ n):=by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      exact (add_le_add_left (ih (Nat.le_of_succ_le hn)) 1).trans
        (Order.coheight_add_one_le (step n hn))
  unfold cycleLength
  rw [Module.length_quotient]
  exact (chain p7000 le_rfl).trans (Order.coheight_anti le_sup_left)

private theorem degree_ge_one {P : Ideal Jets5} (hp : P.IsPrime)
    (hd : (affineHilbertPolynomial P).natDegree = 3) : 1 ≤ affineDegree P := by
  let H := affineHilbertPolynomial P
  let d := affineHilbertFunction P
  have expand (x : ℚ) : H.eval x = H.coeff 0 + H.coeff 1*x + H.coeff 2*x^2 + H.coeff 3*x^3 := by
    change H.natDegree = 3 at hd
    rw [Polynomial.eval_eq_sum_range, hd]
    norm_num [Finset.sum_range_succ]
  obtain ⟨n, hn⟩ := exists_eval_affineHilbertPolynomial P
  have atN (i : ℕ) : H.eval ((n+i : ℕ) : ℚ) = d (n+i) := hn _ (Nat.le_add_right ..)
  let z := (d (n+3) : ℤ) - 3*(d (n+2) : ℤ) + 3*(d (n+1) : ℤ) - (d (n+0) : ℤ)
  have hz : (z : ℚ) = affineDegree P := by
    have e : affineDegree P = 6*H.coeff 3 := by
      rw [affineDegree, Polynomial.leadingCoeff, hd]
      norm_num [H, Nat.factorial]
    have diff : 6*H.coeff 3 =
        (d (n+3) : ℚ) - 3*(d (n+2) : ℚ) + 3*(d (n+1) : ℚ) - (d (n+0) : ℚ) := by
      rw [← atN 3,← atN 2, ← atN 1, ← atN 0, expand, expand, expand,expand]
      push_cast
      ring
    rw [e,diff]
    simp [z]
  have hpos : (0 : ℚ) < (z : ℚ) := by rw [hz]; exact affineDegree_pos hp.ne_top
  have hi : (0 : ℤ) < z := by exact_mod_cast hpos
  rw [← hz]
  exact_mod_cast (show (1 : ℤ) ≤ z by omega)

def wall (p q : Jets5) := Ideal.span {p} ⊔ Ideal.span {q}

variable {p q : Jets5} {W : Ideal Jets5}

lemma wall_dim (hp : Irreducible p) (hq : ¬ p ∣ q) (hw : (wall p q).IsMinimalPrime W) :
    (affineHilbertPolynomial W).natDegree = 3 := by
  have h0 : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp.prime
  have h1 := natDegree_affineHilbertPolynomial_span_singleton_add_one hp.ne_zero h0.ne_top
  have h2 := principalCut_natDegree_affineHilbertPolynomial_add_one
    (show q ∉ Ideal.span {p} by simpa only [Ideal.mem_span_singleton] using hq) hw
  rw [Nat.card_fin] at h1
  omega

lemma stable_wall (hp : Irreducible p) (hq : ¬ p ∣ q) (hw : (wall p q).IsMinimalPrime W)
    (hn : p.totalDegree * q.totalDegree < p7000)
    (D : Derivation BaseField Jets5 Jets5) (hDp : D p = 0) (hDq : D q = 0)
    {x : Jets5} (hx : x ∈ W) : D x ∈ W := by
  have hstable : ∀ y ∈ wall p q, D y ∈ wall p q := by
    intro y hy
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨f,rfl⟩ := Ideal.mem_span_singleton.mp ha
    obtain ⟨g,rfl⟩ := Ideal.mem_span_singleton.mp hb
    simp only [map_add,Derivation.leibniz,hDp,hDq,smul_zero,mul_zero,add_zero,smul_eq_mul]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)))
      (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)))
  by_contra h
  have hge := stable_length hw.isPrime hw.le D hstable hx h
  have h0 : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp.prime
  have ht := bezout_proper_cut h0
    (show q ∉ Ideal.span {p} by simpa only [Ideal.mem_span_singleton] using hq)
  have := hw.isPrime
  have he : cycleLength (wall p q) W = (cycleWeight (wall p q) W : ℕ∞) := by
    unfold cycleWeight
    rw [dite_eq_left hw.isPrime]
    exact (ENat.natCast_toNat (ht.1 W hw)).symm
  rw [he] at hge
  have hu : (cycleWeight (wall p q) W : ℚ) ≤ (p.totalDegree : ℚ)*q.totalDegree := by
    rw [←affineDegree_span_singleton hp.ne_zero]
    refine le_trans ?_ ht.2
    have hn' (K : Ideal Jets5) (hk : K ∈ (wall p q).minimalPrimesFinset) :
        0 ≤ (cycleWeight (wall p q) K : ℚ) * affineDegree K :=
      mul_nonneg (by positivity) (affineDegree_pos (Ideal.mem_minimalPrimesFinset.mp hk).isPrime.ne_top).le
    exact (le_mul_of_one_le_right (by positivity) (degree_ge_one hw.isPrime (wall_dim hp hq hw))).trans
      (Finset.single_le_sum hn' (Ideal.mem_minimalPrimesFinset.mpr hw))
  have hd : p7000 ≤ cycleWeight (wall p q) W := by exact_mod_cast hge
  exact (not_le_of_gt hn) (hd.trans (by exact_mod_cast hu))

end
end Koala7049.Lift
