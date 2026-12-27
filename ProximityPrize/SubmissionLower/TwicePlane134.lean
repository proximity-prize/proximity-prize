import ProximityPrize.SubmissionLower.TwiceJet134
import ProximityPrize.SubmissionLower.TwiceNorth046
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzCut -/
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Quartz71.Curve
noncomputable section
open MvPolynomial Finset
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000)
open K1 (K I)
open K1_14 (L liftPoly)
open scoped Classical BigOperators
open Koala7000.Bezout3Cap (pointKer4 DimLE4 dimLE4_after_section one_le_lengthAt4)
open Koala7014.Bezout4Cap
open Koala7014.CascadePair (sum_surfs_mixedDeg4_le_I4 minimalPrime_pair_dim2 minimalPrime_surfCut_dim1)
open Koala7000.StaticDiff (one_le_curveDeg4_J0_of_vertical one_le_curveDeg4_U_of_domZ)
open _root_.Koala7014.IsolatedJet22J (lamMode1)
open LiftCost134 (Kcost134)
open Koala7000.FloorBeforeFrob (isolatedCurve22J_of_minimalPrime)
theorem curve_count134 (keep : Keep) (hk₂ : keep.second = false) (M : Model) {Γ : Finset K}
    (F : Family M Γ) (hlo : 0 ≤ M.overhead) (hhi : M.overhead ≤ 5433)
    {f g : Poly4} (hf : Irreducible f) (hp : onPlane f = f) (hg : onPlane g = g) (hnd : ¬f ∣ g)
    {x y : Class4} (hx : Chamber4 x.1) (hy : Chamber4 y.1)
    (hfx : HasCap4 f x) (hgy : HasCap4 g y)
    {l : Cap4} (hkeep : Admissible keep l) (hch : Chamber4 l) (hpos : 1 ≤ l.1)
    {R : ℕ} (heps : 1000 * lamMode1 178363 (131071 + M.overhead.toNat) l < 129 * p7000)
    (hk : Kcost134 178363 (131071 + M.overhead.toNat) l ≤ R)
    (h1 : x.1.1 + y.1.1 ≤ l.1 + 2)
    (h2 : x.1.2.1 + y.1.2.1 ≤ l.2.1 + 1)
    (h3 : x.1.2.2.1 + y.1.2.2.1 = 0)
    (h4 : x.1.2.2.2 + y.1.2.2.2 ≤ l.2.2.2 + 1)
    (hU : I4 x y J0Class4 UClass4 < (p7000 : ℤ))
    {Δ : Finset K} (hs : Δ ⊆ Γ)
    (hvf : ∀ γ ∈ Δ, eval (selectedJet keep M F γ) f = 0)
    (hvg : ∀ γ ∈ Δ, eval (selectedJet keep M F γ) g = 0) :
    10000 * (Δ.card : ℤ) ≤ charge x y l R := by
  have hP := surface_prime hf hp
  have hir : Irreducible (MvPolynomial.X 2 : Poly4) := prime_X.irreducible
  have hgP : g ∉ surface f := by rw [surface_mem hp,hg];exact hnd
  obtain ⟨hdim,hndim⟩ := minimalPrime_pair_dim2 hir (surface_proper hf.ne_zero hp) (surface_min hf hp)
  let J := surface f ⊔ Ideal.span {g}
  let Q (γ : K) := selectedJet keep M F γ
  let pts (C : Ideal Poly4) := Δ.filter fun γ => C ≤ pointKer4 (Q γ)
  let T := J.minimalPrimesFinset.filter fun C => (pts C).Nonempty
  have hmin : ∀ C ∈ T, J.IsMinimalPrime C := fun C hC =>
    Ideal.mem_minimalPrimesFinset.mp (Finset.mem_filter.mp hC).1
  have hall : Δ ⊆ T.biUnion pts := by
    intro γ hγ
    have he : J ≤ pointKer4 (Q γ) := by
      refine sup_le ?_ (by rw [Ideal.span_singleton_le_iff_mem]; exact RingHom.mem_ker.mpr (hvg γ hγ))
      rw [surface,Ideal.span_le]
      rintro P (rfl|rfl)
      · apply RingHom.mem_ker.mpr
        rw [MvPolynomial.eval_X]
        simp [Q,selectedJet,hk₂]
      · exact RingHom.mem_ker.mpr (hvf γ hγ)
    have : (pointKer4 (Q γ)).IsPrime := RingHom.ker_isPrime _
    obtain ⟨C, hm, hle⟩ := Ideal.exists_minimalPrimes_le he
    have hγC : γ ∈ pts C := Finset.mem_filter.mpr ⟨hγ,hle⟩
    exact Finset.mem_biUnion.mpr ⟨C,Finset.mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hm,γ,hγC⟩,hγC⟩
  have hdv := surface_cut_degrees hf hp hgP hx hy hfx hgy T hmin
  let k := 131071 + M.overhead.toNat
  have hone : ∀ C ∈ T,
      10000 * ((pts C).card : ℚ) ≤ 10000 * curveDeg4 C J0Class4 + 10000 * curveDeg4 C UClass4 +
        (R : ℚ) * curveDeg4 C (l,0) := by
    intro C hC
    have hc := hmin C hC
    obtain ⟨hc1,hc0⟩ := minimalPrime_surfCut_dim1 hP hdim hndim hgP hc
    have hnonneg (v : Class4) : 0 ≤ curveDeg4 C v :=
      mixedDeg4_nonneg _ C {0} (by simpa using hc1)
    have hJ := hnonneg J0Class4
    have hV := hnonneg UClass4
    have hL := hnonneg (l,0)
    have hRL := mul_nonneg (Nat.cast_nonneg (α := ℚ) R) hL
    by_cases hsingle : (pts C).card ≤ 1
    · have hb : ((pts C).card : ℚ) ≤ 1 := by exact_mod_cast hsingle
      obtain ⟨γ,hγ⟩ := (Finset.mem_filter.mp hC).2
      have ha : C ≤ pointKer4 (Q γ) := (Finset.mem_filter.mp hγ).2
      by_cases hx3 : MvPolynomial.X 3 - MvPolynomial.C (Q γ 3) ∈ C
      · linarith [one_le_curveDeg4_J0_of_vertical hc.isPrime hc1 hc0 ha hx3]
      · linarith [one_le_curveDeg4_U_of_domZ hc.isPrime hc1 ha hx3]
    obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp (lt_of_not_ge hsingle)
    have hxa : C ≤ pointKer4 (Q a) := (Finset.mem_filter.mp ha).2
    have hxb : C ≤ pointKer4 (Q b) := (Finset.mem_filter.mp hb).2
    have hsub : pts C ⊆ Γ := (Finset.filter_subset _ _).trans hs
    have hz := coordinate_free hc.isPrime hxa hxb
      (show Q a 3 ≠ Q b 3 from fun h => hab (selZ_inj keep M F h))
    have hy0 := coordinate_free hc.isPrime hxa hxb
      (show Q a 0 ≠ Q b 0 from fun h => hab (selY_inj keep M F (hsub ha) (hsub hb) h))
    have hdeg : curveDeg4 C UClass4 < (p7000 : ℚ) := by
      have h := surface_cut_degrees hf hp hgP hx hy hfx hgy {C}
        (fun t ht => (Finset.mem_singleton.mp ht).symm ▸ hc) UClass4 chamber4_U
      rw [Finset.sum_singleton] at h
      exact h.trans_lt (by exact_mod_cast hU)
    have he : J = Ideal.span {MvPolynomial.X 2, f, g} := by
      unfold J surface;rw [Ideal.span_insert,Ideal.span_insert,Ideal.span_insert]
      ac_rfl
    rw [he] at hc
    have hi := isolatedCurve22J_of_minimalPrime (k := 0) (L0 := l)
      hch hpos (by
        change 1000 * (0 * (l.1 - l.2.1) + 235368 + 0 * l.2.1) < 274861129857
        simp) hc.isPrime hc1 hz hy0 hdeg
      chamber4_J0 hx hy
      (by change 1 + _ + _ ≤ l.1 + 3;omega)
      (by change 1 + _ + _ ≤ l.2.1 + 2;omega)
      (by change 1 + _ + _ ≤ l.2.2.1 + 1;omega)
      (by change 2 + _ + _ ≤ l.2.2.2 + 3;omega)
      hasCap4_X_2 hfx hgy hc
    have hi' := selected_jet134 keep M F hlo hhi l C hkeep (retune (T' := 178363) (k' := 131071 + M.overhead.toNat) hi heps)
      (pts C) hsub (fun γ hγ f hf => by
        have h0 : C ≤ pointKer4 (Q γ) := (Finset.mem_filter.mp hγ).2
        exact RingHom.mem_ker.mp (h0 hf))
    rw [deg4Cap_eq_curveDeg4 hc1 hch] at hi'
    push_cast at hi'
    have hkk : (Kcost134 178363 k l : ℚ) ≤ (R : ℚ) := by exact_mod_cast hk
    have hll := mul_le_mul_of_nonneg_right hkk hL
    unfold k at hll
    linarith
  have hb : (Δ.card : ℚ) ≤ ∑ C ∈ T, ((pts C).card : ℚ) := by
    exact_mod_cast (Finset.card_le_card hall).trans (Finset.card_biUnion_le)
  have ht := Finset.sum_le_sum hone
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at ht
  have hc : 10000 * (Δ.card : ℚ) ≤ (charge x y l R : ℚ) := by
    unfold charge
    push_cast
    linarith [hdv J0Class4 chamber4_J0,hdv UClass4 chamber4_U,mul_le_mul_of_nonneg_left (hdv (l,0) hch) (Nat.cast_nonneg (α := ℚ) R)]
  exact_mod_cast hc
end
end Quartz71.Curve
end

set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzScalar -/
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open _root_.Koala7014.IsolatedJet22J (IsolatedCurve22J_7014 lamMode1)
open LiftCost134 (Kcost134)
open Koala7014.Bezout4Cap
open Bezoutian3Cap7000 (baseFieldEquivRatFunc baseFieldEquivRatFunc_algebraMap)
namespace Curve
variable {d e l R : ℕ} {P : Poly4}
theorem value_plane134 (M : Model) (G : Family M t) (hlo : 0 ≤ M.overhead)
    (hhi : M.overhead ≤ 5433) (hΓ : Γ ⊆ t) (hp : P ≠ 0)
    (h₁ : P.degreeOf 1 = 0) (h₂ : P.degreeOf 2 = 0) (hd : P.degreeOf 0 ≤ d)
    (he : P.degreeOf 3 ≤ e) (hp0 : 1 ≤ l) (hl : d ≤ l + 1) (hdp : d < p7000)
    (heps : 1000 * lamMode1 178363 (131071 + M.overhead.toNat) (l,0,0,0) < 129 * p7000)
    (hk : Kcost134 178363 (131071 + M.overhead.toNat) (l,0,0,0) ≤ R)
    (hv : ∀ z ∈ Γ, eval (selectedJet value M G z) P = 0) :
    10000 * Γ.card ≤ 10000 * d + 10000 * e + R * l * e := by
  have hir : Irreducible (MvPolynomial.X 1 : Poly4) := prime_X.irreducible
  have hy : Chamber4 (((d,0,0,0),e) : Class4).1 := by simp [Chamber4]
  have hfix : onPlane (MvPolynomial.X 1) = MvPolynomial.X 1 := by simp [onPlane]
  have hkeep : Admissible value (l,0,0,0) := ⟨Or.inr rfl,Or.inr rfl⟩
  have hu : I4 (ray2,0) ((d,0,0,0),e) J0Class4 UClass4 < (p7000 : ℤ) := by
    simpa [I4,M4,M4Z,cap4Z,ray2,J0Class4,UClass4] using hdp
  have hx : Chamber4 ((ray2,0) : Class4).1 := chamber4_ray2
  have hv' : ∀ z ∈ Γ, eval (selectedJet value M G z) (MvPolynomial.X 1) = 0 := by
    intro z _
    rw [eval_X]
    rfl
  have h := curve_count134 value rfl M G hlo hhi hir hfix (onPlane_fixed h₂)
    (value_proper hp h₁) hx hy hasCap4_X_1 (value_class h₁ h₂ hd he) hkeep
    (by simp [Chamber4]) hp0 heps hk (by change 1+d ≤ l+2;omega)
    (by change 1+0 ≤ 0+1;decide) (by change 0+0=0;decide) (by change 1+0 ≤ 0+1;decide) hu hΓ hv' hv
  rw [value_charge] at h
  exact_mod_cast h
end Curve
end Quartz71
end
end
end Twice
