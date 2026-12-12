import ArkLib.Data.MvPolynomial.WeightedDegree
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Tactic
import ProximityPrize.SubmissionLower.Jet4_Subcase2bCore
import ProximityPrize.SubmissionLower.Jet4_SymbolicPower

set_option Elab.async false

set_option autoImplicit false

namespace Koala6977.Low.Frobenius

open MvPolynomial

/-- All monomials of a fixed Frobenius coordinate lift with the same residue vector. -/
theorem weight_with_residue {n : ℕ} {K : Type*} [Field K]
    {g v : MvPolynomial (Fin n) K} (hg : g ≠ 0) (q : ℕ) (a : Fin n →₀ ℕ)
    (hs : ∀ d ∈ g.support, q • d + a ∈ v.support) (w : Fin n → ℕ) :
    q * g.weightedTotalDegree w + Finsupp.weight w a ≤ v.weightedTotalDegree w := by
  classical
  obtain ⟨d, hd, heq⟩ := Finset.exists_mem_eq_sup g.support
    (Finset.nonempty_iff_ne_empty.mpr (by simpa using hg)) (Finsupp.weight w)
  have h := MvPolynomial.le_weightedTotalDegree w (hs d hd)
  change q * (g.support.sup (Finsupp.weight w)) + _ ≤ _
  rw [heq]
  simpa [map_add, map_nsmul, nsmul_eq_mul] using h

/-- For a large enough characteristic power, integer rounding is exact coordinatewise. -/
theorem rounded_le {r q k d x : ℕ} (hr : 0 < r) (hk : k*r ≤ 2*q+r)
    (hs : r*d < q) (hx : q*x ≤ k*d) : x ≤ 2*d/r := by
  apply (Nat.le_div_iff_mul_le hr).2
  by_contra! hn
  have ha := Nat.mul_le_mul_right r hx
  have hb := Nat.mul_le_mul_right d hk
  have hc := Nat.mul_le_mul_left q (show 2*d+1 ≤ x*r by omega)
  nlinarith only [ha,hb,hc,hs]

theorem scale_bounds {r q : ℕ} (hr : 0 < r) :
    2*q ≤ ((2*q+r-1)/r)*r ∧ ((2*q+r-1)/r)*r ≤ 2*q+r := by
  have h := Nat.div_add_mod (2*q+r-1) r
  have hrem := Nat.mod_lt (2*q+r-1) hr
  rw [Nat.mul_comm r] at h
  omega

theorem rounded_eq {r q k d : ℕ} (hr : 0 < r) (hq : 0 < q)
    (hl : 2*q ≤ k*r) (hh : k*r ≤ 2*q+r) (hs : r*d < q) :
    k*d/q = 2*d/r := by
  apply Nat.le_antisymm
  · exact rounded_le hr hh hs (by simpa only [Nat.mul_comm q] using Nat.div_mul_le_self (k*d) q)
  · apply (Nat.le_div_iff_mul_le hq).2
    have hu := Nat.div_mul_le_self (2*d) r
    have ha := Nat.mul_le_mul_right d hl
    have hb := Nat.mul_le_mul_left q hu
    apply Nat.le_of_mul_le_mul_right _ hr
    nlinarith only [ha,hb]

/-- The last-variable residue accounts for weight in every lifted exponent. -/
theorem split_weight {q k D t u x c a : ℕ} (ht : c*t ≤ D)
    (hdiv : q*u+a=k*t) (h : q*x+c*a ≤ k*D) :
    q*x ≤ k*(D-c*t) + q*(c*u) := by
  have hd : D-c*t+c*t=D := Nat.sub_add_cancel ht
  have he := congrArg (fun z => k*z) hd
  have hv := congrArg (fun z => c*z) hdiv
  nlinarith only [h, he, hv]

end Koala6977.Low.Frobenius
namespace Koala6977.Low.Frobenius

open MvPolynomial Koala6978.Jet4.AlgGeo
open scoped BigOperators

/-- Choose a Frobenius coordinate that sees a specified input monomial. Its
residues work for all support weights, even when the coefficient field is imperfect. -/
theorem coordinate_at {n : ℕ} {K : Type*} [Field K]
    (p : ℕ) [Fact p.Prime] [CharP K p] (e : ℕ)
    {v : MvPolynomial (Fin n) K} {m : Fin n →₀ ℕ} (hm : m ∈ v.support) :
    ∃ g : MvPolynomial (Fin n) K, g ≠ 0 ∧
      (∀ I : Ideal _, v ∈ frobeniusIdeal I (p^e) → g ∈ I) ∧
      ∀ w : Fin n → ℕ,
        p^e * g.weightedTotalDegree w +
          Finsupp.weight w (Finsupp.equivFunOnFinite.symm (fun i => m i % (p^e))) ≤
          v.weightedTotalDegree w := by
  classical
  let q := p^e
  have hq : 0 < q := pow_pos (Fact.out : p.Prime).pos e
  let a : Fin n → Fin q := fun i => ⟨m i % q, Nat.mod_lt _ hq⟩
  let d : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => m i / q
  have hsplit : q • d + remToFinsupp a = m := by
    ext i
    exact Nat.div_add_mod (m i) q
  let b := Module.Basis.ofVectorSpace K (FrobSpace K p e)
  have hm0 : (⟨v.coeff m⟩ : FrobSpace K p e) ≠ 0 :=
    fun h => (MvPolynomial.mem_support_iff.mp hm) (congrArg FrobSpace.val h)
  have hr0 : b.repr ⟨v.coeff m⟩ ≠ 0 :=
    fun h => hm0 (b.repr.injective (h.trans (map_zero _).symm))
  obtain ⟨j,hj⟩ := Finsupp.support_nonempty_iff.mpr hr0
  let g := frobCoord p e b j a v
  have hgd : g.coeff d ≠ 0 := by
    change (frobCoord p e b j a v).coeff d ≠ 0
    rw [coeff_frobCoord, hsplit]
    exact Finsupp.mem_support_iff.mp hj
  have hg : g ≠ 0 := by
    intro h
    apply hgd
    simp [h]
  refine ⟨g,hg,fun I h => frobCoord_mem_of_mem_frobeniusIdeal p e b j a I h,?_⟩
  intro w
  apply weight_with_residue hg q (remToFinsupp a) _ w
  intro u hu
  by_contra hh
  have hz := MvPolynomial.notMem_support_iff.mp hh
  have hgu := MvPolynomial.mem_support_iff.mp hu
  apply hgu
  change (frobCoord p e b j a v).coeff u = 0
  rw [coeff_frobCoord, hz]
  change (b.repr 0) j = 0
  simp

/-- A common symbolic power yields one nonzero common row. The residue at
the highest degree of any chosen variable is retained in every weight bound. -/
theorem extract_top {n : ℕ} {K : Type*} [Field K]
    (p : ℕ) [Fact p.Prime] [CharP K p] (e : ℕ)
    {ι : Type*} (U : Finset ι) (P : ι → Ideal (MvPolynomial (Fin n) K))
    (hP : ∀ i ∈ U, (P i).IsPrime) (hht : ∀ i ∈ U, (P i).height ≤ 2)
    {f : MvPolynomial (Fin n) K} (hf : f ≠ 0)
    (r : ℕ) (hr : 0 < r) (i₀ : Fin n)
    (hvan : ∀ i (hi : i ∈ U), haveI := hP i hi
      algebraMap _ (Localization.AtPrime (P i)) f ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime (P i)) ^ r) :
    let q := p^e
    let k := (2*q+r-1)/r
    ∃ g : MvPolynomial (Fin n) K, g ≠ 0 ∧ (∀ i ∈ U, g ∈ P i) ∧
      ∀ w : Fin n → ℕ, q*g.weightedTotalDegree w +
        w i₀ * ((k*f.degreeOf i₀) % q) ≤ k*f.weightedTotalDegree w := by
  classical
  let q := p^e
  let k := (2*q+r-1)/r
  have hx : ∀ i ∈ U, f^k ∈ frobeniusIdeal (P i) q := by
    intro i hi
    let _ := hP i hi
    apply mem_frobeniusIdeal_of_mem_maximalIdeal_pow p e (h := 2) (by decide) (hht i hi)
    rw [map_pow]
    have hpow := Ideal.pow_mem_pow (hvan i hi) k
    rw [← pow_mul] at hpow
    exact Ideal.pow_le_pow_right (by simpa only [Nat.mul_comm r k] using (scale_bounds (q:=q) hr).1) hpow
  have hv := pow_ne_zero k hf
  obtain ⟨m,hm,hdeg⟩ := Finset.exists_mem_eq_sup (f^k).support
    (MvPolynomial.support_nonempty.mpr hv) (fun m => m i₀)
  have ht : m i₀ = k * f.degreeOf i₀ := by
    rw [← MvPolynomial.degreeOf_pow_eq i₀ f k hf, MvPolynomial.degreeOf_eq_sup]
    exact hdeg.symm
  obtain ⟨g,hg,hgI,hgw⟩ := coordinate_at p e hm
  refine ⟨g,hg,fun i hi => hgI _ (hx i hi),?_⟩
  intro w
  let a : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => m i % q
  have hw : w i₀*(m i₀ % q) ≤ Finsupp.weight w a := by
    rw [Finsupp.weight_eq_sum]
    have h := Finset.single_le_sum (f := fun i : Fin n => a i • w i) (fun i _ => Nat.zero_le _) (Finset.mem_univ i₀)
    simpa [a, nsmul_eq_mul, Nat.mul_comm] using h
  rw [ht] at hw
  exact ((Nat.add_le_add_left hw _).trans (hgw w)).trans (MvPolynomial.weightedTotalDegree_pow_le w f k)

end Koala6977.Low.Frobenius
namespace Koala6977.Low.Frobenius

open MvPolynomial

theorem rounded_split {q k r D t c x : ℕ} (hr : 0 < r) (hq : 0 < q)
    (hl : 2*q ≤ k*r) (hh : k*r ≤ 2*q+r) (hD : r*D < q) (ht : r*t < q)
    (hct : c*t ≤ D) (hx : q*x+c*((k*t)%q) ≤ k*D) :
    x ≤ 2*(D-c*t)/r+c*(2*t/r) := by
  let u := k*t/q
  have he : u = 2*t/r := rounded_eq hr hq hl hh ht
  have ha : q*u + (k*t)%q = k*t := Nat.div_add_mod _ _
  have hb := split_weight hct ha hx
  have hc : q*(x-c*u) ≤ k*(D-c*t) := by rw [Nat.mul_sub]; omega
  have hd : r*(D-c*t) < q := (Nat.mul_le_mul_left r (Nat.sub_le _ _)).trans_lt hD
  have hh' := rounded_le hr hh hd hc
  rw [← he]
  omega

/-- One common row realizes all three separately rounded coordinates. The
two additional bounds charge the last-variable residue of a top monomial. -/
theorem extract_box {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {ι : Type*} (U : Finset ι) (P : ι → Ideal (MvPolynomial (Fin 4) K))
    (hP : ∀ i ∈ U, (P i).IsPrime) (hht : ∀ i ∈ U, (P i).height ≤ 2)
    {f : MvPolynomial (Fin 4) K} (hf : f ≠ 0) {r B J T : ℕ} (hr : 0 < r)
    (hb : f.totalDegree ≤ B) (hj : f.weightedTotalDegree (fun i => i.val) ≤ J)
    (ht : f.degreeOf 3 ≤ T)
    (hvan : ∀ i (hi : i ∈ U), haveI := hP i hi
      algebraMap _ (Localization.AtPrime (P i)) f ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime (P i)) ^ r) :
    ∃ g : MvPolynomial (Fin 4) K, g ≠ 0 ∧ (∀ i ∈ U, g ∈ P i) ∧
      g.totalDegree ≤ 2*B/r ∧ g.weightedTotalDegree (fun i => i.val) ≤ 2*J/r ∧
      g.degreeOf 3 ≤ 2*T/r ∧
      g.totalDegree ≤ 2*(B-f.degreeOf 3)/r + 2*f.degreeOf 3/r ∧
      g.weightedTotalDegree (fun i => i.val) ≤ 2*(J-3*f.degreeOf 3)/r + 3*(2*f.degreeOf 3/r) := by
  let e := r*(B+J+T+1)
  let q := p^e
  let k := (2*q+r-1)/r
  have hq : 0 < q := pow_pos (Fact.out : p.Prime).pos _
  have hbig : e < q := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
  have hB : r*B < q := (Nat.mul_le_mul_left r (by omega : B ≤ B+J+T+1)).trans_lt hbig
  have hJ : r*J < q := (Nat.mul_le_mul_left r (by omega : J ≤ B+J+T+1)).trans_lt hbig
  have hT : r*T < q := (Nat.mul_le_mul_left r (by omega : T ≤ B+J+T+1)).trans_lt hbig
  have hft := (Nat.mul_le_mul_left r ht).trans_lt hT
  obtain ⟨g,hg,hI,hw⟩ := extract_top p e U P hP hht hf r hr (3 : Fin 4) hvan
  have hb' := hw (1 : Fin 4 → ℕ)
  simp only [MvPolynomial.weightedTotalDegree_one, Pi.one_apply, one_mul] at hb'
  have hj' := hw (fun i : Fin 4 => i.val)
  have ht' := hw (Pi.single (3 : Fin 4) 1)
  simp only [MvPolynomial.weightedTotalDegree_piSingle, Pi.single_eq_same, one_mul] at ht'
  change q*g.totalDegree + _ ≤ k*f.totalDegree at hb'
  change q*(g.weightedTotalDegree _) + 3*((k*f.degreeOf 3)%q) ≤ k*(f.weightedTotalDegree _) at hj'
  change q*g.degreeOf 3 + _ ≤ k*f.degreeOf 3 at ht'
  have hb2 := hb'.trans (Nat.mul_le_mul_left k hb)
  have hj2 := hj'.trans (Nat.mul_le_mul_left k hj)
  have ht2 := ht'.trans (Nat.mul_le_mul_left k ht)
  have hscale : 2*q ≤ k*r ∧ k*r ≤ 2*q+r := scale_bounds hr
  have hlast : 3*(f.degreeOf 3) ≤ J := by
    classical
    obtain ⟨m,hm,he⟩ := Finset.exists_mem_eq_sup f.support
      (MvPolynomial.support_nonempty.mpr hf) (fun m => m 3)
    have hle := MvPolynomial.le_weightedTotalDegree (fun i : Fin 4 => i.val) hm
    rw [Finsupp.weight_eq_sum] at hle
    have h := Finset.single_le_sum (f := fun i : Fin 4 => m i • i.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (3 : Fin 4))
    rw [MvPolynomial.degreeOf_eq_sup, he]
    simpa [nsmul_eq_mul, Nat.mul_comm] using (h.trans hle).trans hj
  refine ⟨g,hg,hI,rounded_le hr hscale.2 hB ((Nat.le_add_right _ _).trans hb2),rounded_le hr hscale.2 hJ ((Nat.le_add_right _ _).trans hj2),
    rounded_le hr hscale.2 hT ((Nat.le_add_right _ _).trans ht2),?_,?_⟩
  · simpa only [one_mul] using rounded_split (c:=1) hr hq hscale.1 hscale.2 hB hft
      (by simpa using (MvPolynomial.degreeOf_le_totalDegree f 3).trans hb) (by simpa using hb2)
  · exact rounded_split hr hq hscale.1 hscale.2 hJ hft hlast hj2

end Koala6977.Low.Frobenius
namespace Koala6977.Low.Frobenius

open Koala6978.Jet4.Subcase2bCore
open MvPolynomial

private theorem Kprime : Fact K1.p.Prime := ⟨Koala6978.Jet4.AlgGeo.k1_p_prime⟩

/-- Native 69.77 interface in precisely the symbolic powers and three shape
coordinates used by the R7 checker. The bounds refer to the same extracted row. -/
theorem shape_extract_K1p {k ι : Type*} [Field k] [CharP k K1.p]
    (U : Finset ι) (P : ι → Ideal (MvPolynomial (Fin 4) k))
    (hP : ∀ i ∈ U, (P i).IsPrime) (hh : ∀ i ∈ U, (P i).height ≤ 2)
    {r B J : ℕ} (hr : 0 < r) {f : MvPolynomial (Fin 4) k} (hf : f ≠ 0)
    (hB : (shape4 f).b ≤ B) (hJ : (shape4 f).j ≤ J)
    (hs : ∀ i (hi : i ∈ U), @MemSymbolicPower 4 k _ (P i) (hP i hi) r f) :
    let t := (shape4 f).t
    ∃ g : MvPolynomial (Fin 4) k, g ≠ 0 ∧ (∀ i ∈ U, g ∈ P i) ∧
      (shape4 g).b ≤ min (2*B/r) (2*(B-t)/r + 2*t/r) ∧
      (shape4 g).j ≤ min (2*J/r) (2*(J-3*t)/r + 3*(2*t/r)) ∧
      (shape4 g).t ≤ 2*t/r := by
  let := Kprime
  obtain ⟨g,hg,hm,hb,hj,ht,hbt,hjt⟩ := extract_box K1.p U P hP hh hf hr hB hJ (le_refl _) hs
  exact ⟨g,hg,hm,le_min hb hbt,le_min hj hjt,ht⟩

/-- A deleted monomial subspace must consist entirely of witnesses to one
box. Its nonzero polynomials have a forbidden top last-variable degree. -/
theorem flag_rank {k ι : Type*} [Field k] [CharP k K1.p]
    (U : Finset ι) (P : ι → Ideal (MvPolynomial (Fin 4) k))
    (hP : ∀ i ∈ U, (P i).IsPrime) (hh : ∀ i ∈ U, (P i).height ≤ 2)
    (V : Submodule k (MvPolynomial (Fin 4) k)) (A S : Finset (Fin 4 →₀ ℕ))
    (hV : V ≤ restrictSupport k (A : Set (Fin 4 →₀ ℕ))) (hSA : S ⊆ A)
    (r B J T : ℕ) (hr : 0 < r) (bad : ℕ → Prop)
    (hS : ∀ n ∈ S, n ∈ Box4Support B J T ∧ bad (n 3))
    (hvan : ∀ f ∈ V, ∀ i (hi : i ∈ U), @MemSymbolicPower 4 k _ (P i) (hP i hi) r f)
    (reject : ∀ t ≤ T, bad t → ∀ g : MvPolynomial (Fin 4) k, g ≠ 0 →
      (∀ i ∈ U, g ∈ P i) →
      (shape4 g).b ≤ min (2*B/r) (2*(B-t)/r + 2*t/r) →
      (shape4 g).j ≤ min (2*J/r) (2*(J-3*t)/r + 3*(2*t/r)) →
      (shape4 g).t ≤ 2*t/r → False) :
    Module.finrank k V + S.card ≤ A.card := by
  classical
  let W := restrictSupport k (S : Set (Fin 4 →₀ ℕ))
  let := restrictSupport_finite (R := k) A.finite_toSet
  have hWA : W ≤ restrictSupport k (A : Set (Fin 4 →₀ ℕ)) := by
    intro f hf
    exact (mem_restrictSupport_iff k).mpr (fun n hn => hSA ((mem_restrictSupport_iff k).mp hf hn))
  have hz : V ⊓ W = ⊥ := by
    apply eq_bot_iff.mpr
    intro f hf
    change f = 0
    by_contra hf0
    have hsupp := (mem_restrictSupport_iff k).mp hf.2
    have hbox : f ∈ Box4Submodule k B J T :=
      (mem_restrictSupport_iff k).mpr fun n hn => (hS _ (hsupp hn)).1
    obtain ⟨hb,hj,ht⟩ := mem_box4Submodule_iff.mp hbox
    obtain ⟨n,hn,he⟩ := Finset.exists_mem_eq_sup f.support (support_nonempty.mpr hf0) (fun n => n 3)
    have ht' : (shape4 f).t = n 3 := by change f.degreeOf 3 = _; rw [degreeOf_eq_sup,he]
    obtain ⟨g,hg,hm,hbg,hjg,htg⟩ := shape_extract_K1p U P hP hh hr hf0 hb hj (hvan _ hf.1)
    exact reject _ ht (ht' ▸ (hS _ (hsupp hn)).2) g hg hm hbg hjg htg
  have h := grassmann_inf_finrank hV hWA
  rw [hz,finrank_bot,add_zero] at h
  simpa [W,finrank_restrictSupport_finset] using h

end Koala6977.Low.Frobenius
