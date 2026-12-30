import ProximityPrize.SubmissionLower.Sky043
set_option Elab.async false
set_option linter.all false

section
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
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
open Koala7014.IsolatedJet22J (Kcost1 lamMode1)
open Koala7000.FloorBeforeFrob (isolatedCurve22J_of_minimalPrime)
def onPlane : Poly4 →ₐ[BaseField] Poly4 := aeval ![MvPolynomial.X 0,MvPolynomial.X 1,0,MvPolynomial.X 3]
lemma onPlane_fixed {P : Poly4} (hP : P.degreeOf 2 = 0) : onPlane P = P := by
  classical
  have hmem : ∀ m ∈ P.support, m 2 = 0 := by
    intro m hm
    rw [degreeOf_eq_sup] at hP
    exact Nat.eq_zero_of_le_zero ((Finset.le_sup (f := fun t : Fin 4 →₀ ℕ => t 2) hm).trans hP.le)
  conv_lhs => rw [P.as_sum,map_sum]
  conv_rhs => rw [P.as_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by intro i; simp), Fin.prod_univ_four,hmem _ hm]
  simp [onPlane,algebraMap_eq]
lemma van_plane (P : Poly4) : MvPolynomial.X 2 ∣ P - onPlane P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [onPlane]
  | add p q hp hq => rw [map_add,add_sub_add_comm]; exact dvd_add hp hq
  | mul_X p k hp =>
    have hk : (MvPolynomial.X 2 : Poly4) ∣ MvPolynomial.X k - onPlane (MvPolynomial.X k) := by
      fin_cases k <;> simp [onPlane]
    rw [map_mul]
    convert dvd_add (dvd_mul_of_dvd_left hp (MvPolynomial.X k))
      (dvd_mul_of_dvd_right hk (onPlane p)) using 1
    ring
def surface (f : Poly4) := Ideal.span {MvPolynomial.X 2,f}
lemma surface_mem {f : Poly4} (hplane : onPlane f = f) (Q : Poly4) :
    Q ∈ surface f ↔ f ∣ onPlane Q := by
  have he : surface f = Ideal.span {MvPolynomial.X 2} ⊔ Ideal.span {f} := by
    rw [surface,Ideal.span_insert,sup_comm]
  rw [he]
  constructor
  · intro h
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp h
    obtain ⟨u,rfl⟩ := Ideal.mem_span_singleton.mp ha
    obtain ⟨v,rfl⟩ := Ideal.mem_span_singleton.mp hb
    have hv : onPlane (MvPolynomial.X 2) = 0 := by simp [onPlane]
    rw [map_add,map_mul,map_mul,hv,hplane,zero_mul,zero_add]
    exact dvd_mul_right _ _
  · intro h
    have h1 := Ideal.mem_span_singleton.mpr (van_plane Q)
    have h2 := Ideal.mem_span_singleton.mpr h
    exact Submodule.mem_sup.mpr ⟨_,h1,_,h2,sub_add_cancel _ _⟩
lemma surface_prime {f : Poly4} (hf : Irreducible f) (hplane : onPlane f = f) :
    (surface f).IsPrime := by
  have hp := UniqueFactorizationMonoid.irreducible_iff_prime.mp hf
  constructor
  · intro htop
    have hu := (surface_mem hplane 1).mp (by rw [htop]; trivial)
    rw [map_one] at hu
    exact hf.not_isUnit (isUnit_of_dvd_one hu)
  · intro a b hab
    rw [surface_mem hplane,map_mul] at hab
    rw [surface_mem hplane,surface_mem hplane]
    exact hp.dvd_or_dvd hab
lemma surface_min {f : Poly4} (hf : Irreducible f) (hplane : onPlane f = f) :
    (Ideal.span {MvPolynomial.X 2,f}).IsMinimalPrime (surface f) :=
  ⟨⟨surface_prime hf hplane,le_rfl⟩,fun _ h _ => h.2⟩
lemma surface_proper {f : Poly4} (hf : f ≠ 0) (hplane : onPlane f = f) :
    ¬ MvPolynomial.X 2 ∣ f := by
  rintro ⟨a,ha⟩
  apply hf
  calc
    f = onPlane f := hplane.symm
    _ = 0 := by rw [ha,map_mul];simp [onPlane]
lemma surface_cut_degrees {f g : Poly4} (hf : Irreducible f)
    (hplane : onPlane f = f) (hg : g ∉ surface f) {x y : Class4}
    (hx : Chamber4 x.1) (hy : Chamber4 y.1)
    (hfx : HasCap4 f x) (hgy : HasCap4 g y)
    (T : Finset (Ideal Poly4))
    (hT : ∀ C ∈ T, (surface f ⊔ Ideal.span {g}).IsMinimalPrime C)
    (v : Class4) (hv : Chamber4 v.1) :
    ∑ C ∈ T, curveDeg4 C v ≤ (I4 x y J0Class4 v : ℚ) := by
  let P := surface f
  have hP := surface_prime hf hplane
  have hmin := surface_min hf hplane
  have hir : Irreducible (MvPolynomial.X 2 : Poly4) := prime_X.irreducible
  have hn := surface_proper hf.ne_zero hplane
  obtain ⟨hd,hnd⟩ := minimalPrime_pair_dim2 hir hn hmin
  let cs : Fin 4 → Class4 := ![v,y,unitClass4,unitClass4]
  have hcov : CoversCoords4 cs := coversCoords4_of_unit (i := 2) (by simp [cs,leClass4,leCap4])
  have hc : ∀ i, Chamber4 (cs i).1 := fun i => by
    fin_cases i <;> first | exact hv | exact hy | exact chamber4_unit
  have hdiv := divisorBound4_poly4 hcov P {0} 1 hP (by decide) (by simpa using hd)
    g (by simpa [cs] using hgy) hg T id (fun _ => 1) (Set.injOn_id _)
    (fun C hC => ⟨hT C hC, one_le_lengthAt4 (hT C hC)⟩)
  have hsum : ∑ C ∈ T, ((1 : ℕ) : ℚ) * mixedDeg4 cs C {0} = ∑ C ∈ T, curveDeg4 C v := by
    refine Finset.sum_congr rfl fun C hC => ?_
    rw [Nat.cast_one, one_mul]
    have hdim := (minimalPrime_surfCut_dim1 hP hd hnd hg (hT C hC)).1
    exact mixedDeg4_curve_eq_curveDeg4 hdim hc
      (by simp [cs,leClass4,leCap4,addClass4,addCap4,unitClass4,unitCap4])
  dsimp only [id] at hdiv
  rw [hsum,show insert (1 : Fin 4) ({0} : Finset (Fin 4)) = {0,1} by decide] at hdiv
  have hb := sum_surfs_mixedDeg4_le_I4 chamber4_J0 hx hv hy hir hn hasCap4_X_2 hfx
    {P} (fun S hS => by rw [Finset.mem_singleton.mp hS]; exact hmin)
  rw [Finset.sum_singleton,I4_symm01,I4_symm23,I4_symm12] at hb
  exact hdiv.trans hb
lemma coordinate_free {C : Ideal Poly4} (hC : C.IsPrime)
    {a b : Fin 4 → BaseField} (ha : C ≤ pointKer4 a) (hb : C ≤ pointKer4 b)
    {i : Fin 4} (hab : a i ≠ b i) :
    ∀ f : Polynomial BaseField, f ≠ 0 → Polynomial.aeval (MvPolynomial.X i) f ∉ C := by
  intro f
  induction hdeg : f.natDegree using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    intro hf h
    have hev : f.eval (a i) = 0 := by
      have h0 := RingHom.mem_ker.mp (ha h)
      have he : MvPolynomial.eval a (Polynomial.aeval (MvPolynomial.X i) f) = f.eval (a i) := by
        clear hdeg ih hf h h0 n
        induction f using Polynomial.induction_on' with
        | add p q hp hq => simp [map_add,hp,hq]
        | monomial n r => simp [Polynomial.eval_monomial]
      rwa [he] at h0
    obtain ⟨g,hg⟩ := Polynomial.dvd_iff_isRoot.mpr hev
    rw [hg,map_mul] at h
    rcases hC.mem_or_mem h with h1|h2
    · have hb0 := RingHom.mem_ker.mp (hb h1)
      simp only [map_sub,Polynomial.aeval_X,Polynomial.aeval_C,MvPolynomial.algebraMap_eq,
        MvPolynomial.eval_X,MvPolynomial.eval_C,sub_eq_zero] at hb0
      exact hab hb0.symm
    · have hg0 : g ≠ 0 := fun he => hf (by rw [hg,he,mul_zero])
      have hd := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero (a i)) hg0
      rw [← hg,Polynomial.natDegree_X_sub_C] at hd
      exact ih g.natDegree (by omega) g rfl hg0 h2
theorem selZ_inj (keep : Keep) (M : Model) {Γ : Finset K} (F : Family M Γ) :
    Function.Injective fun γ => selectedJet keep M F γ 3 := by
  intro a b he
  have hm : M.label a = M.label b := by
    apply (algebraMap K L).injective
    apply Polynomial.C_injective
    exact IsFractionRing.injective (Polynomial L) BaseField he
  exact sub_left_inj.mp hm
lemma selY_inj (keep : Keep) (M : Model) {Γ : Finset K} (F : Family M Γ) :
    Set.InjOn (fun γ => selectedJet keep M F γ 0) (Γ : Set K) := by
  intro a ha b hb he
  apply F.distinct ha hb
  have hL : liftPoly (F.scalar a) = liftPoly (F.scalar b) :=
    IsFractionRing.injective (Polynomial L) BaseField he
  exact Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL
def charge (x y : Class4) (l : Cap4) (R : ℕ) : ℤ :=
  10000 * I4 x y J0Class4 J0Class4 + 10000 * I4 x y J0Class4 UClass4 +
  (R : ℤ) * I4 x y J0Class4 (l,0)
theorem curve_count (keep : Keep) (hk₂ : keep.second = false) (M : Model) {Γ : Finset K}
    (F : Family M Γ) (hlo : 0 ≤ M.overhead) (hhi : M.overhead ≤ 5433)
    {f g : Poly4} (hf : Irreducible f) (hp : onPlane f = f) (hg : onPlane g = g) (hnd : ¬f ∣ g)
    {x y : Class4} (hx : Chamber4 x.1) (hy : Chamber4 y.1)
    (hfx : HasCap4 f x) (hgy : HasCap4 g y)
    {l : Cap4} (hkeep : Admissible keep l) (hch : Chamber4 l) (hpos : 1 ≤ l.1)
    {R : ℕ} (heps : 1000 * lamMode1 178363 (131071 + M.overhead.toNat) l < 129 * p7000)
    (hk : Kcost1 178363 (131071 + M.overhead.toNat) l ≤ R)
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
    have hi' := selected_jet keep M F hlo hhi l C hkeep (retune (T' := 178363) (k' := 131071 + M.overhead.toNat) hi heps)
      (pts C) hsub (fun γ hγ f hf => by
        have h0 : C ≤ pointKer4 (Q γ) := (Finset.mem_filter.mp hγ).2
        exact RingHom.mem_ker.mp (h0 hf))
    rw [deg4Cap_eq_curveDeg4 hc1 hch] at hi'
    push_cast at hi'
    have hkk : (Kcost1 178363 k l : ℚ) ≤ (R : ℚ) := by exact_mod_cast hk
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
end

section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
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
open Koala7014.IsolatedJet22J (IsolatedCurve22J_7014 lamMode1 Kcost1)
open Koala7014.Bezout4Cap
open Bezoutian3Cap7000 (baseFieldEquivRatFunc baseFieldEquivRatFunc_algebraMap)
namespace Curve
variable {d e l R : ℕ} {P : Poly4}
theorem value_class (h₁ : P.degreeOf 1 = 0) (h₂ : P.degreeOf 2 = 0)
    (hd : P.degreeOf 0 ≤ d) (he : P.degreeOf 3 ≤ e) :
    HasCap4 P ((d,0,0,0),e) := by
  intro m hm
  have h0 := (le_degreeOf_of_mem_support 0 hm).trans hd
  have h1 := (le_degreeOf_of_mem_support 1 hm).trans h₁.le
  have h2 := (le_degreeOf_of_mem_support 2 hm).trans h₂.le
  have h3 := (le_degreeOf_of_mem_support 3 hm).trans he
  exact ⟨h3,h2,by omega,by omega,by change m 0 + m 1 + m 2 ≤ d; omega⟩
theorem value_proper (hp : P ≠ 0) (h₁ : P.degreeOf 1 = 0) : ¬ MvPolynomial.X 1 ∣ P := by
  rintro ⟨f,hf⟩
  have hn : f ≠ 0 := fun h => hp (hf.trans (by rw [h,mul_zero]))
  rw [hf,degreeOf_mul_eq (X_ne_zero _) hn,degreeOf_X] at h₁
  simp at h₁
theorem value_charge (d e l R : ℕ) :
    charge (ray2,0) ((d,0,0,0),e) (l,0,0,0) R =
      10000 * (d : ℤ) + 10000 * (e : ℤ) + (R : ℤ) * l * e := by
  simp [charge,I4,M4,M4Z,cap4Z,ray2,J0Class4,UClass4]
  ring
theorem value_plane (M : Model) (G : Family M t) (hlo : 0 ≤ M.overhead)
    (hhi : M.overhead ≤ 5433) (hΓ : Γ ⊆ t) (hp : P ≠ 0)
    (h₁ : P.degreeOf 1 = 0) (h₂ : P.degreeOf 2 = 0) (hd : P.degreeOf 0 ≤ d)
    (he : P.degreeOf 3 ≤ e) (hp0 : 1 ≤ l) (hl : d ≤ l + 1) (hdp : d < p7000)
    (heps : 1000 * lamMode1 178363 (131071 + M.overhead.toNat) (l,0,0,0) < 129 * p7000)
    (hk : Kcost1 178363 (131071 + M.overhead.toNat) (l,0,0,0) ≤ R)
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
  have h := curve_count value rfl M G hlo hhi hir hfix (onPlane_fixed h₂)
    (value_proper hp h₁) hx hy hasCap4_X_1 (value_class h₁ h₂ hd he) hkeep
    (by simp [Chamber4]) hp0 heps hk (by change 1+d ≤ l+2;omega)
    (by change 1+0 ≤ 0+1;decide) (by change 0+0=0;decide) (by change 1+0 ≤ 0+1;decide) hu hΓ hv' hv
  rw [value_charge] at h
  exact_mod_cast h
end Curve
end Quartz71
end
end

/- QuartzLinear -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset Polynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
section Transfer
open Matrix
variable {R E D ι : Type*} [CommRing R] [Field E] [Field D] [Fintype ι] [DecidableEq ι]
theorem specialize_kernel {j : R →+* E} (hj : Function.Injective j) (ρ : R →+* D)
    (A : Matrix ι ι R) {v : ι → E} (hne : v ≠ 0) (hv : (A.map j) *ᵥ v = 0) :
    ∃ w ≠ 0, (A.map ρ) *ᵥ w = 0 := by
  have hd := Matrix.exists_mulVec_eq_zero_iff.mp ⟨v,hne,hv⟩
  apply Matrix.exists_mulVec_eq_zero_iff.mpr
  have hz := hj (((j.map_det A).trans hd).trans (map_zero j).symm)
  exact (ρ.map_det A).symm.trans (by rw [hz,map_zero])
end Transfer
section Linear
variable {k : ℕ}
private abbrev Grid (k : ℕ) := Fin k ⊕ Fin k
private def rows {R : Type*} [CommRing R] (s y : Grid k → R) :
    Matrix (Grid k) (Grid k) R :=
  Matrix.of fun i => Sum.elim
    (fun j : Fin k => y i * s i ^ j.val)
    (fun j : Fin k => s i ^ j.val)
private theorem rows_map {R E : Type*} [CommRing R] [CommRing E]
    (s y : Grid k → R) (j : R →+* E) :
    (rows s y).map j = rows (j ∘ s) (j ∘ y) := by
  ext i b
  cases b <;> simp only [Matrix.map_apply,rows,Matrix.of_apply,Sum.elim_inl,
    Sum.elim_inr,Function.comp_apply,map_mul,map_pow]
private theorem rows_mul {R : Type*} [CommRing R] (s y v : Grid k → R) (i : Grid k) :
    (rows s y).mulVec v i =
      y i * (∑ j : Fin k, s i ^ j.val * v (.inl j)) +
        ∑ j : Fin k, s i ^ j.val * v (.inr j) := by
  rw [Matrix.mulVec_apply,dotProduct,Fintype.sum_sum_type,mul_sum]
  simp only [Matrix.row,rows,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr,mul_assoc]
private theorem rows_injective {E : Type*} [Field E] {s y v : Grid k → E} {d : E}
    (hl : Function.Injective (fun j : Fin k => s (.inl j)))
    (hr : Function.Injective (fun j : Fin k => s (.inr j)))
    (he : ∀ j, y (.inl j) = d) (hne : ∀ j, y (.inr j) ≠ d)
    (hv : (rows s y).mulVec v = 0) : v = 0 := by
  have ha : (fun j : Fin k => d * v (.inl j) + v (.inr j)) = 0 := by
    apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero hl
    intro i
    have h := congrFun hv (.inl i)
    rw [rows_mul,he,mul_sum] at h
    simp only [mul_add,sum_add_distrib]
    simpa only [Pi.zero_apply,mul_left_comm d] using h
  have hb : (fun j : Fin k => v (.inl j)) = 0 := by
    apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero hr
    intro i
    have h := congrFun hv (.inr i)
    rw [rows_mul,Pi.zero_apply] at h
    have hc : ∑ j : Fin k, s (.inr i) ^ j.val * (d * v (.inl j) + v (.inr j)) = 0 := by
      simp only [show ∀ j : Fin k, d * v (.inl j) + v (.inr j) = 0 from fun j => congrFun ha j,
        mul_zero,sum_const_zero]
    simp only [mul_add,sum_add_distrib,← mul_left_comm d,← mul_sum] at hc
    apply (mul_eq_zero.mp (show (y (.inr i) - d) *
        (∑ j : Fin k, s (.inr i) ^ j.val * v (.inl j)) = 0 by
      rw [sub_mul]
      exact sub_eq_zero.mpr (add_right_cancel (h.trans hc.symm)))).resolve_left
    exact sub_ne_zero.mpr (hne i)
  ext j
  cases j with
  | inl j => exact congrFun hb j
  | inr j =>
    have h : d * v (.inl j) + v (.inr j) = 0 := congrFun ha j
    simpa only [show v (.inl j) = 0 from congrFun hb j,mul_zero,zero_add,Pi.zero_apply] using h
private theorem rows_kernel {E : Type*} [Field E] {s y : Grid k → E}
    {P Q : Polynomial E} (hp : P.natDegree < k) (hq : Q.natDegree < k)
    (hn : P ≠ 0 ∨ Q ≠ 0)
    (hv : ∀ j, y j * P.eval (s j) + Q.eval (s j) = 0) :
    ∃ v ≠ 0, (rows s y).mulVec v = 0 := by
  let v : Grid k → E := Sum.elim (fun j => P.coeff j.val) (fun j => Q.coeff j.val)
  refine ⟨v,?_,?_⟩
  · intro h
    rcases hn with hn|hn
    · exact leadingCoeff_ne_zero.mpr hn (congrFun h (.inl ⟨_,hp⟩))
    · exact leadingCoeff_ne_zero.mpr hn (congrFun h (.inr ⟨_,hq⟩))
  · funext i
    rw [rows_mul,Pi.zero_apply]
    have h := hv i
    rw [eval_eq_sum_range' hp,eval_eq_sum_range' hq,← Fin.sum_univ_eq_sum_range,
      ← Fin.sum_univ_eq_sum_range] at h
    simpa only [v,Sum.elim_inl,Sum.elim_inr,mul_comm ((s i)^_)] using h
private theorem choose_distinct {Γ : Finset K} (h : k ≤ Γ.card) :
    ∃ f : Fin k → K, Function.Injective f ∧ ∀ i, f i ∈ Γ := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin k) ≤ Fintype.card Γ by simpa using h)
  exact ⟨fun i => (f i).val,Subtype.val_injective.comp f.injective,fun i => (f i).property⟩
theorem linear_split {e : ℕ} {P Q : Polynomial XField}
    (hP : P.natDegree ≤ e) (hQ : Q.natDegree ≤ e) (hn : P ≠ 0 ∨ Q ≠ 0)
    (hv : ∀ z ∈ Γ, physical (g z) * P.eval (seed z) + Q.eval (seed z) = 0) :
    SplitAt r g Γ e := by
  intro i
  by_contra! hbad
  obtain ⟨l,hl,hleft⟩ := choose_distinct (k := e+1) hbad.1
  obtain ⟨m,hm,hright⟩ := choose_distinct (k := e+1) hbad.2
  let z : Grid (e+1) → K := Sum.elim l m
  have hz (j) : z j ∈ Γ := by
    cases j with
    | inl j => exact (mem_filter.mp (hleft j)).1
    | inr j => exact (mem_filter.mp (hright j)).1
  let s (j) := C (algebraMap K L (z j))
  let y (j) := liftPoly (g (z j))
  let ρ := evalRingHom (algebraMap K L (P1.node i))
  let ι := algebraMap (Polynomial L) XField
  have hs : ι ∘ s = seed ∘ z := by
    funext j
    exact RatFunc.algebraMap_C _
  obtain ⟨v,hv₀,hv₁⟩ := rows_kernel (s := seed ∘ z) (y := ι ∘ y)
    (Nat.lt_succ_iff.mpr hP) (Nat.lt_succ_iff.mpr hQ) hn (fun j => hv (z j) (hz j))
  rw [← hs,← rows_map] at hv₁
  obtain ⟨u,hu₀,hu₁⟩ := specialize_kernel (RatFunc.algebraMap_injective L) ρ (rows s y) hv₀ hv₁
  rw [rows_map] at hu₁
  have hse (j) : (ρ ∘ s) j = algebraMap K L (z j) := eval_C
  have hye (j) : (ρ ∘ y) j = algebraMap K L ((g (z j)).eval (P1.node i)) :=
    eval_map_apply _ _
  refine hu₀ (rows_injective (d := algebraMap K L (r i)) ?_ ?_ ?_ ?_ hu₁)
  · intro x y h
    simp only [hse] at h
    exact hl ((algebraMap K L).injective h)
  · intro x y h
    simp only [hse] at h
    exact hm ((algebraMap K L).injective h)
  · intro j
    rw [hye]
    exact congrArg (algebraMap K L) (mem_filter.mp (hleft j)).2
  · intro j h
    rw [hye] at h
    exact (mem_filter.mp (hright j)).2 ((algebraMap K L).injective h)
theorem Input.linear_value (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    {e : ℕ} (he : 1 ≤ e) {P Q : Polynomial XField}
    (hP : P.natDegree ≤ e) (hQ : Q.natDegree ≤ e) (hn : P ≠ 0 ∨ Q ≠ 0)
    (hv : ∀ z ∈ Γ, physical (g z) * P.eval (seed z) + Q.eval (seed z) = 0) :
    Γ.card < 7 * e :=
  h.lt_seven hΓ he (linear_split hP hQ hn hv)
end Linear
end Quartz71
end
end

/- QuartzSlices -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {H : Law} {d : Fin 4 →₀ ℕ} {i j : ℕ}
theorem seed_frob (z : K) : seed (σ z) = seed z ^ p := by
  change seed (z ^ p) = seed z ^ p
  simp only [seed,map_pow]
def tag (d : Fin 4 →₀ ℕ) : ℕ := d 2 + p * d 3
def seedDegree (H : Law) : ℕ := degreeOf 2 H + p * degreeOf 3 H
def sliceSupport (H : Law) (i j : ℕ) :=
  H.support.filter fun d => d 0 = i ∧ d 1 = j
def slice (H : Law) (i j : ℕ) : Polynomial XField :=
  ∑ d ∈ sliceSupport H i j, Polynomial.monomial (tag d) (H.coeff d)
theorem slice_degree (H : Law) (i j : ℕ) : (slice H i j).natDegree ≤ seedDegree H := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  have hs : d ∈ H.support := (mem_filter.mp hd).1
  exact (Polynomial.natDegree_monomial_le _).trans
    (Nat.add_le_add (le_degreeOf_of_mem_support 2 hs)
      (Nat.mul_le_mul_left _ (le_degreeOf_of_mem_support 3 hs)))
theorem tag_inj (h : degreeOf 2 H < p) : Set.InjOn tag (sliceSupport H i j) := by
  intro u hu v hv he
  obtain ⟨hu,hu₀,hu₁⟩ := mem_filter.mp hu
  obtain ⟨hv,hv₀,hv₁⟩ := mem_filter.mp hv
  have hu₂ := (le_degreeOf_of_mem_support 2 hu).trans_lt h
  have hv₂ := (le_degreeOf_of_mem_support 2 hv).trans_lt h
  unfold tag at he
  unfold Soft.Twist.p at hu₂ hv₂ he
  ext k
  fin_cases k
  · exact hu₀.trans hv₀.symm
  · exact hu₁.trans hv₁.symm
  · change u 2 = v 2
    omega
  · change u 3 = v 3
    omega
theorem slice_coeff (h : degreeOf 2 H < p) (hd : d ∈ sliceSupport H i j) :
    (slice H i j).coeff (tag d) = H.coeff d := by
  rw [slice,Polynomial.finsetSum_coeff,sum_eq_single_of_mem d hd,Polynomial.coeff_monomial_same]
  intro u hu hne
  exact Polynomial.coeff_monomial_of_ne _ (fun he => hne (tag_inj h hd hu he).symm)
theorem slice_ne (h : degreeOf 2 H < p) (hd : d ∈ H.support) :
    slice H (d 0) (d 1) ≠ 0 := by
  have hc := slice_coeff (i := d 0) (j := d 1) h (mem_filter.mpr ⟨hd,rfl,rfl⟩)
  intro hz
  rw [hz,Polynomial.coeff_zero] at hc
  exact (mem_support_iff.mp hd) hc.symm
theorem slice_zero_bound (h : degreeOf 2 H < p) (hd : d ∈ H.support)
    (hv : ∀ z ∈ Γ, (slice H (d 0) (d 1)).eval (seed z) = 0) :
    Γ.card ≤ seedDegree H :=
  (Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero (slice_ne h hd)
    seed_injective.injOn hv).trans (slice_degree ..)
def jetIndex (d : Fin 4 →₀ ℕ) := (d 0,d 1)
theorem eval_slices (S : Finset (ℕ × ℕ)) (hs : ∀ d ∈ H.support, jetIndex d ∈ S)
    (u v : XField) (z : K) :
    eval ![u,v,seed z,seed (σ z)] H =
      ∑ k ∈ S, u ^ k.1 * v ^ k.2 * (slice H k.1 k.2).eval (seed z) := by
  rw [eval_eq',← sum_fiberwise_of_maps_to hs]
  refine sum_congr rfl fun k _ => ?_
  rw [slice,Polynomial.eval_finsetSum,mul_sum]
  have he : (H.support.filter fun d => jetIndex d = k) = sliceSupport H k.1 k.2 := by
    cases k
    ext d
    simp only [mem_filter,sliceSupport,jetIndex,Prod.mk.injEq]
  rw [he]
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨_,hd₀,hd₁⟩ := mem_filter.mp hd
  rw [Polynomial.eval_monomial,Fin.prod_univ_four,hd₀,hd₁]
  change H.coeff d * (u ^ k.1 * v ^ k.2 * seed z ^ d 2 * seed (σ z) ^ d 3) = _
  rw [seed_frob,tag,pow_add,pow_mul]
  ac_rfl
theorem eval_linear_slices (hu : degreeOf 0 H ≤ 1) (hv : degreeOf 1 H = 0)
    (g : Decoders) (z : K) :
    eval (point g z) H =
      physical (g z) * (slice H 1 0).eval (seed z) + (slice H 0 0).eval (seed z) := by
  have hs : ∀ d ∈ H.support, jetIndex d ∈ ({(1,0),(0,0)} : Finset (ℕ × ℕ)) := by
    intro d hd
    have h₀ := (le_degreeOf_of_mem_support 0 hd).trans hu
    have h₁ := (le_degreeOf_of_mem_support 1 hd).trans hv.le
    simp only [jetIndex,mem_insert,mem_singleton,Prod.mk.injEq]
    omega
  rw [point,eval_slices _ hs]
  simp
theorem Input.linear_law (h : Input r g t B V F a w) (hΓ : Γ ⊆ t) (hn : H ≠ 0)
    (hu : degreeOf 0 H ≤ 1) (hv : degreeOf 1 H = 0) (hm : degreeOf 2 H < p)
    (he : 1 ≤ seedDegree H) (hh : Counts g Γ H) :
    Γ.card < 7 * seedDegree H := by
  refine h.linear_value hΓ he (slice_degree H 1 0) (slice_degree H 0 0) ?_ ?_
  · obtain ⟨d,hd⟩ := support_nonempty.mpr hn
    have h₀ := (le_degreeOf_of_mem_support 0 hd).trans hu
    have h₁ := (le_degreeOf_of_mem_support 1 hd).trans hv.le
    have hc := slice_ne hm hd
    rw [show d 1 = 0 by omega] at hc
    rcases show d 0 = 1 ∨ d 0 = 0 by omega with h₀|h₀
    · exact .inl (h₀ ▸ hc)
    · exact .inr (h₀ ▸ hc)
  · intro z hz
    rw [← eval_linear_slices hu hv]
    exact hh z hz
end Quartz71
end
end

/- QuartzValue -/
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
open scoped Classical Polynomial
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala7014.IsolatedJet22J (lamMode1 Kcost1)
open Bezoutian3Cap7000 (baseFieldEquivRatFunc baseFieldEquivRatFunc_algebraMap)
namespace Curve
def toBase : Law →+* Poly4 := MvPolynomial.map baseFieldEquivRatFunc.symm.toRingHom
def scalarPoint (g : Decoders) (z : K) : Fin 4 → XField := ![physical (g z),0,0,seed z]
theorem toBase_support (H : Law) : (toBase H).support = H.support :=
  support_map_of_injective _ baseFieldEquivRatFunc.symm.toRingHom.injective
theorem toBase_ne {H : Law} (h : H ≠ 0) : toBase H ≠ 0 := by
  rw [← support_nonempty,toBase_support]
  exact support_nonempty.mpr h
theorem toBase_degree (H : Law) (i : Fin 4) : degreeOf i (toBase H) = degreeOf i H := by
  rw [degreeOf_eq_sup,degreeOf_eq_sup,toBase_support]
theorem toBase_point (g : Decoders) (z : K) :
    baseFieldEquivRatFunc.symm.toRingHom ∘ scalarPoint g z = point4 value g z := by
  funext i
  apply baseFieldEquivRatFunc.injective
  change baseFieldEquivRatFunc (baseFieldEquivRatFunc.symm _) = _
  rw [AlgEquiv.apply_symm_apply]
  fin_cases i
  · exact (baseFieldEquivRatFunc_algebraMap _).symm
  · exact (map_zero baseFieldEquivRatFunc).symm
  · exact (map_zero baseFieldEquivRatFunc).symm
  · change seed z = baseFieldEquivRatFunc
      (algebraMap (Polynomial L) BaseField (Polynomial.C (algebraMap K L z)))
    rw [baseFieldEquivRatFunc_algebraMap,RatFunc.algebraMap_C]
    rfl
theorem toBase_eval (h : Input r g t B V F a w) (H : Law) (z : K)
    (hv : eval (scalarPoint g z) H = 0) :
    eval (selectedJet value _ (fromInput h) z) (toBase H) = 0 := by
  rw [fromInput_jet,← toBase_point,toBase,← map_eval,hv,map_zero]
end Curve
open Quartz71.Curve
variable {H : Law} {d e l R : ℕ}
theorem Input.scalar_cost (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (hp : H ≠ 0) (h₁ : H.degreeOf 1 = 0) (h₂ : H.degreeOf 2 = 0)
    (hd : H.degreeOf 0 ≤ d) (he : H.degreeOf 3 ≤ e) (hp0 : 1 ≤ l)
    (hl : d ≤ l + 1) (hdp : d < p7000)
    (heps : 1000 * lamMode1 178363 (131071 + (B.natDegree-a)) (l,0,0,0) < 129 * p7000)
    (hk : Kcost1 178363 (131071 + (B.natDegree-a)) (l,0,0,0) ≤ R)
    (hv : ∀ z ∈ Γ, eval (scalarPoint g z) H = 0) :
    10000 * Γ.card ≤ 10000 * d + 10000 * e + R * l * e := by
  have ht : (model r (B.natDegree-a)).overhead ≤ 5433 := by
    have := h.upper
    simp only [model]
    omega
  have h₁' := (toBase_degree H 1).trans h₁
  have h₂' := (toBase_degree H 2).trans h₂
  have hd' := (toBase_degree H 0).le.trans hd
  have he' := (toBase_degree H 3).le.trans he
  have hm : (model r (B.natDegree-a)).overhead.toNat = B.natDegree-a := by simp [model]
  exact value_plane _ (fromInput h) (by simp [model]) ht hΓ (toBase_ne hp)
    h₁' h₂' hd' he' hp0 hl hdp (by rw [hm]; exact heps) (by rw [hm]; exact hk)
    (fun z hz => toBase_eval h H z (hv z hz))
theorem Input.scalar_small (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (hp : H ≠ 0) (h₁ : H.degreeOf 1 = 0) (h₂ : H.degreeOf 2 = 0)
    (hd : H.degreeOf 0 ≤ d) (he : H.degreeOf 3 ≤ e) (hlo : 2 ≤ d) (hhi : d ≤ 448)
    (hv : ∀ z ∈ Γ, eval (scalarPoint g z) H = 0) :
    10000 * Γ.card ≤ 10000 * d + 10000 * e + 89000 * (d-1) * e := by
  have hb := h.upper
  obtain ⟨heps,hk⟩ := value_cost (d := d-1) (k := 131071 + (B.natDegree-a))
    (by omega) (by omega)
  exact h.scalar_cost hΓ hp h₁ h₂ hd he (by omega) (by omega) (hhi.trans_lt (by decide))
    heps hk hv
end Quartz71
end
end
end
end

section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzCompress -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
abbrev Exp4 := Fin 4 →₀ ℕ
def reindex (H : Law) (S : Finset Exp4) (f : Exp4 → Exp4) : Law :=
  ∑ d ∈ S, monomial (f d) (H.coeff d)
variable {H : Law} {S : Finset Exp4} {f : Exp4 → Exp4} {d : Exp4} {i : Fin 4} {k : ℕ}
theorem reindex_coeff (hf : Set.InjOn f S) (hd : d ∈ S) :
    (reindex H S f).coeff (f d) = H.coeff d := by
  rw [reindex,coeff_sum,sum_eq_single_of_mem d hd,coeff_monomial,ite_eq_left rfl]
  intro u hu hne
  rw [coeff_monomial,ite_eq_right (fun he => hne (hf hu hd he))]
theorem reindex_ne (hf : Set.InjOn f S) (hd : d ∈ S) (hh : d ∈ H.support) :
    reindex H S f ≠ 0 := by
  have hc := reindex_coeff (H := H) hf hd
  intro hz
  simp only [hz,AddMonoidAlgebra.coeff_zero] at hc
  exact (mem_support_iff.mp hh) hc.symm
theorem reindex_degree (hc : ∀ d ∈ S, f d i ≤ k) : degreeOf i (reindex H S f) ≤ k := by
  rw [degreeOf_eq_sup]
  apply Finset.sup_le_iff.mpr
  intro u hu
  unfold reindex at hu
  obtain ⟨d,hd,he⟩ := mem_biUnion.mp (support_sum hu)
  rw [support_monomial] at he
  split at he
  · exact (notMem_empty _ he).elim
  · rw [mem_singleton] at he
    exact he ▸ hc d hd
theorem reindex_eval (H : Law) (S : Finset Exp4) (f : Exp4 → Exp4) (P : Fin 4 → XField) :
    eval P (reindex H S f) =
      ∑ d ∈ S, H.coeff d * (P 0 ^ f d 0 * P 1 ^ f d 1 * P 2 ^ f d 2 * P 3 ^ f d 3) := by
  rw [reindex,map_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [eval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Fin.prod_univ_four]
def packExp (d : Exp4) : Exp4 :=
  Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) + Finsupp.single 3 (tag d)
@[simp] theorem packExp0 (d : Exp4) : packExp d 0 = d 0 := by simp [packExp]
@[simp] theorem packExp1 (d : Exp4) : packExp d 1 = d 1 := by simp [packExp]
@[simp] theorem packExp2 (d : Exp4) : packExp d 2 = 0 := by simp [packExp]
@[simp] theorem packExp3 (d : Exp4) : packExp d 3 = tag d := by simp [packExp]
def pack (H : Law) : Law := reindex H H.support packExp
theorem pack_ne (hm : degreeOf 2 H < p) (hn : H ≠ 0) : pack H ≠ 0 := by
  obtain ⟨d,hd⟩ := support_nonempty.mpr hn
  refine reindex_ne ?_ hd hd
  intro u hu v hv he
  have hs (j : Fin 4) := DFunLike.congr_fun he j
  have h₀ := hs 0
  have h₁ := hs 1
  have h₃ := hs 3
  simp only [packExp0,packExp1,packExp3] at h₀ h₁ h₃
  exact tag_inj (i := v 0) (j := v 1) hm (mem_filter.mpr ⟨hu,h₀,h₁⟩)
    (mem_filter.mpr ⟨hv,rfl,rfl⟩) h₃
theorem pack_degree0 (H : Law) : degreeOf 0 (pack H) ≤ degreeOf 0 H := by
  refine reindex_degree fun d hd => ?_
  rw [packExp0]
  exact le_degreeOf_of_mem_support 0 hd
theorem pack_degree1 (H : Law) : degreeOf 1 (pack H) ≤ degreeOf 1 H := by
  refine reindex_degree fun d hd => ?_
  rw [packExp1]
  exact le_degreeOf_of_mem_support 1 hd
theorem pack_degree2 (H : Law) : degreeOf 2 (pack H) = 0 := by
  exact Nat.eq_zero_of_le_zero (reindex_degree fun d _ => (packExp2 d).le)
theorem pack_degree3 (H : Law) : degreeOf 3 (pack H) ≤ seedDegree H := by
  refine reindex_degree fun d hd => ?_
  rw [packExp3]
  exact Nat.add_le_add (le_degreeOf_of_mem_support 2 hd)
    (Nat.mul_le_mul_left _ (le_degreeOf_of_mem_support 3 hd))
theorem pack_eval (H : Law) (u v : XField) (z : K) :
    eval ![u,v,0,seed z] (pack H) = eval ![u,v,seed z,seed (σ z)] H := by
  rw [pack,reindex_eval,eval_eq' _ H]
  refine sum_congr rfl fun d hd => ?_
  rw [Fin.prod_univ_four,packExp0,packExp1,packExp2,packExp3,pow_zero,mul_one]
  change H.coeff d * (u ^ d 0 * v ^ d 1 * seed z ^ tag d) =
    H.coeff d * (u ^ d 0 * v ^ d 1 * seed z ^ d 2 * seed (σ z) ^ d 3)
  rw [seed_frob,tag,pow_add,pow_mul,mul_assoc (u ^ d 0 * v ^ d 1)]
theorem pack_scalar (hv : degreeOf 1 H = 0) (g : Decoders) (z : K) :
    eval (Curve.scalarPoint g z) (pack H) = eval (point g z) H := by
  rw [Curve.scalarPoint,pack_eval,eval_eq',eval_eq']
  refine sum_congr rfl fun d hd => ?_
  have h := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 hd).trans hv.le)
  rw [Fin.prod_univ_four,Fin.prod_univ_four,h,pow_zero,pow_zero]
  rfl
theorem Input.value_small (h : Input r g t B V F a w) (hΓ : Γ ⊆ t) (hn : H ≠ 0)
    {D E : ℕ} (hd : degreeOf 0 H ≤ D) (hv : degreeOf 1 H = 0)
    (hm : degreeOf 2 H < p) (he : seedDegree H ≤ E) (hlo : 2 ≤ D) (hhi : D ≤ 448)
    (hh : Counts g Γ H) :
    10000 * Γ.card ≤ 10000 * D + 10000 * E + 89000 * (D-1) * E := by
  refine h.scalar_small hΓ (pack_ne hm hn)
    (Nat.eq_zero_of_le_zero ((pack_degree1 H).trans hv.le)) (pack_degree2 H)
    ((pack_degree0 H).trans hd) ((pack_degree3 H).trans he) hlo hhi ?_
  intro z hz
  rw [pack_scalar hv]
  exact hh z hz
end Quartz71
end
end

/- QuartzTwist -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {H : Law} {d : Fin 4 →₀ ℕ} {z : K}
theorem jet_index (hd : d ∈ H.support) : d 0 + d 1 ≤ jetDegree H := by
  have h : Finsupp.weight ![1,1,0,0] d ≤ jetDegree H := Finset.le_sup hd
  rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_four] at h
  simpa using h
def atom (H : Law) (i j : ℕ) (z : K) : XField := (slice H i j).eval (seed z)
theorem atom_sum (H : Law) (i j : ℕ) (z : K) :
    atom H i j z = ∑ d ∈ sliceSupport H i j, H.coeff d *
      (seed z ^ d 2 * seed (σ z) ^ d 3) := by
  simp only [atom,slice,Polynomial.eval_finsetSum,Polynomial.eval_monomial,tag,pow_add,
    pow_mul,seed_frob]
end Quartz71
end
end
end

section
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasClock71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
def start : ℚ := val 250000
def middle : ℚ := val 820000
def stopAt : ℚ := val 5310000
structure Schedule (p : Parameters) (c : Phase) (E : ℚ) : Prop where
  minimum : val 12238600 ≤ val p.mass
  first : val 5698460 ≤ val p.gap
  high : E ≤ Dual.E₁
  price : c.L ≤ 72936
  frame : Dual.Frame c E
  cap : ∀ {x : ℚ} {rows : Layers (val p.mass)}, Pressure rows start (val p.gap) Dual.gap x → x ≤ (8477/200)
theorem sched880 : Schedule params880 Dual.first Dual.E₁ :=
  by
  refine ⟨le_rfl,Dual.val_le.mpr (by decide),le_rfl,by decide,Dual.frame_first,?_⟩
  intro x rows hx
  rw [show Dual.gap = val 205000 by norm_num [Dual.gap,Dual.val,Dual.unit,Certificate.rat]] at hx
  exact (cap880 hx).le.trans (by norm_num [Certificate.rat])
theorem schedBase : Schedule paramsBase Dual.first Dual.E₁ :=
  by
  refine ⟨le_rfl,Dual.val_le.mpr (by decide),le_rfl,by decide,Dual.frame_first,?_⟩
  intro x rows hx
  rw [show Dual.gap = val 205000 by norm_num [Dual.gap,Dual.val,Dual.unit,Certificate.rat]] at hx
  exact (capBase hx).le.trans (by norm_num [Certificate.rat])
theorem sched1080 : Schedule params1080 Dual.second Dual.E₂ :=
  by
  refine ⟨Dual.val_le.mpr (by decide),Dual.val_le.mpr (by decide),by norm_num [Dual.E₁,Dual.E₂],
    by decide,Dual.frame_second,?_⟩
  intro x rows hx
  rw [show Dual.gap = val 205000 by norm_num [Dual.gap,Dual.val,Dual.unit,Certificate.rat]] at hx
  exact (cap1080 hx).le.trans (by norm_num [Certificate.rat])
theorem Survey.bottom (ss : Survey N G C E p tab) : val p.mass ≤ age N C ⊥ := by
  have hh : tab.Width (strip 1 0) (age N C ⊥) := by
    constructor
    · exact div_nonneg (Nat.cast_nonneg _) ss.scale.fac.le
    intro i hi hr
    rw [strip,Nat.cast_zero,zero_div] at hr
    obtain ⟨t,d,ht,he,q⟩ := ss.five.layer i hi hr
    rw [← he,age]
    apply div_le_div_of_nonneg_right _ ss.scale.fac.le
    apply Nat.cast_le.mpr
    by_contra! hn
    have hzero : N.V t = ⊥ :=
      bot_unique fun _ hf => by have hv := N.vanish ht hn hf; rw [Submodule.mem_bot] at hv ⊢;exact hv
    apply q.pos
    rw [hzero,show liftSystem Ω (AlgHom.id Ω R) ⊥ = ⊥ by simp [liftSystem]]
    exact bot_unique (enlarge_le (by intro f hf _ _;rw [Submodule.mem_bot] at hf;simp [hf]))
  simpa using tab.integrate (N:=1) (by decide) (x:=fun _ => age N C ⊥)
    (fun j hj => by have : j=0 := by omega
                    subst j;exact hh)
theorem low_dim (hp : P.IsPrime) (hn : P ≠ ⊥) : dim P ≤ 4 := by
  have ht := dim_strict (inferInstance : (⊥ : Ideal R).IsPrime) (bot_lt_iff_ne_bot.mpr hn) hp.ne_top
  rw [dim_zero_ideal,Fintype.card_fin] at ht
  omega
theorem under_top (hp : P.IsPrime) (hd : dim P ≤ 4) :
    ∃ j, j ≤ N.T ∧ (∀ J : Ideal R, J.IsPrime → J < P → j ≤ N.top J) ∧
    ∃ J : Ideal R, J.IsPrime ∧ J < P ∧ j = N.top J := by
  have hb : ⊥ < P := bot_lt_iff_ne_bot.mpr (by
    intro he;rw [he,dim_zero_ideal,Fintype.card_fin] at hd;omega)
  have hs : ∃ j, ∃ J : Ideal R, J.IsPrime ∧ J < P ∧ j = N.top J :=
    ⟨_,⊥,inferInstance,hb,rfl⟩
  obtain ⟨J,hj,hj',he⟩ := Nat.find_spec hs
  exact ⟨Nat.find hs,he.trans_le (N.top_le _),fun M hm hl => Nat.find_min' hs ⟨M,hm,hl,rfl⟩,
    J,hj,hj',he⟩
theorem Survey.deep (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (hp : Surface J) (hl : Later N C J 1 start (val p.gap) Dual.gap (τ-start))
    (hm : τ ≤ stopAt) (hu : P.IsPrime) (hj : P < J) : τ ≤ age N C P := by
  by_cases hb : P = ⊥
  · rw [hb]
    exact hm.trans ((Dual.val_le.mpr (by decide : 5310000 ≤ 12238600)).trans (sd.minimum.trans ss.bottom))
  have h₀ := low_dim hu hb
  have h₁ := dim_strict hu hj hp.prime.ne_top
  rw [hp.size] at h₁
  rcases (show dim P = 3 ∨ dim P = 4 by omega) with he|he
  · exact le_trans (by linarith : τ ≤ start+(τ-start)) (hl.2.2.1 P hu hj he)
  apply le_trans _ (hl.2.1 P hu hj he)
  exact hm.trans (le_trans (show stopAt ≤ start+val 5698460 by
    norm_num [stopAt,start,Dual.val,Dual.unit,Certificate.rat]) (add_le_add_right sd.first _))
theorem Survey.reading (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (hp : Surface J) (hl : Later N C J 1 start (val p.gap) Dual.gap (τ-start))
    (hm : τ ≤ stopAt) (hn : middle < τ) : Reading J (cartDegree E τ) := by
  obtain ⟨j,hj,hi,M,hM,hlt,he⟩ := under_top (N:=N) hp.prime (by rw [hp.size];decide)
  have ha : τ ≤ (j:ℚ)/unitC C := he.symm ▸ ss.deep sd hp hl hm hM hlt
  have hb : τ-start ≤ ((j-N.top J:ℕ):ℚ)/unitC C :=
    division_gap ss.scale.fac ha (show age N C J ≤ start from hl.1)
  have hu : 0 < τ-start := sub_pos.mpr (lt_trans (show start < middle by norm_num [start,middle,Dual.val,Dual.unit,Certificate.rat]) hn)
  have hd : 1 ≤ cartDegree E τ := by
    apply (le_div_iff₀ hu).mpr
    have hh : stopAt < 1 := by norm_num [stopAt,Dual.val,Dual.unit,Certificate.rat]
    have hz : 0 ≤ start := Dual.val_nn _
    linarith only [hm,hh,hz,ss.scale.large]
  apply hp.reading ss.weights hj (ss.box _) hi hd
  have heq : ((G+2*C:ℕ):ℚ)*88024 = (E+2)*unitC C := by
    push_cast
    rw [ss.scale.ratio,Atlas71.Physical.factor]
    ring
  rw [heq,cartDegree,← mul_div_assoc]
  apply (le_div_iff₀ hu).mpr
  have hx := (le_div_iff₀ ss.scale.fac).mp hb
  have he := ss.scale.large
  change (E+2)*unitC C*(τ-start) ≤ _
  convert mul_le_mul_of_nonneg_right hx (show 0 ≤ E+2 by linarith) using 1
  ring
end Iris71.Geo
end
end

/- IrisCurveGrid -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Rect
open Module Submodule Polynomial
open scoped Polynomial.Bivariate
variable {D E : Type} [Field D] [Field E] [Algebra D E]
variable {d w : ℕ} {F : D[X][Y]}
def columns (α β : E) (d w : ℕ) (i : ↥(shape d w)) : E := α^i.val.2 * β^i.val.1
theorem eval_columns (α β : E) (c : ↥(shape d w) → D) :
    evalGrid D α β d w c = ∑ j, c j • columns α β d w j := by
  change aevalAeval α β (∑ j, monomial j.val.1 (monomial j.val.2 (c j))) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← C_mul_X_pow_eq_monomial,← C_mul_X_pow_eq_monomial]
  simp [columns,Algebra.smul_def,mul_assoc]
theorem span_columns (D : Type) [Field D] [Algebra D E] (α β : E) (d w : ℕ) :
    span D (Set.range (columns α β d w)) = (evalGrid D α β d w).range := by
  classical
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨Pi.single i 1,by rw [eval_columns];simp [Pi.single_apply]⟩
  · rintro _ ⟨c,rfl⟩
    rw [eval_columns]
    exact Submodule.sum_mem _ (fun i _ => smul_mem _ _ (subset_span (Set.mem_range_self _)))
theorem Grid.has_coeff (h : Iris71.Rect.Grid F d w) (hF : F ≠ 0) :
    ∃ i, sample d w 0 0 F i ≠ 0 := by
  by_contra! ht
  exact hF (h.read_zero (funext ht))
theorem Grid.relation (h : Iris71.Rect.Grid F d w) (α β : E) :
    ∑ j, sample d w 0 0 F j • columns α β d w j = aevalAeval α β F := by
  rw [← eval_columns]
  exact congrArg (aevalAeval α β) h.rebuild
end Iris71.Rect
end
end

/- IrisCurveRows -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Submodule Polynomial
variable {D E L ι : Type} [Field D] [Field E] [Field L] [Fintype ι]
variable [Algebra D E] [Algebra D L] [Module.Finite D E] [Algebra.IsSeparable D E]
variable {v : ι → E}
theorem span_rows (L : Type) [Field L] [Algebra D L] [Module.Finite D L]
    [IsNormalClosure D E L] (hv : LinearIndependent D v) :
    span L (Set.range (fun f : E →ₐ[D] L => fun i => f (v i))) = ⊤ := by
  classical
  have ht : span L (Set.range (AlgHom.toLinearMap : (E →ₐ[D] L) → E →ₗ[D] L)) = ⊤ := by
    apply (linearIndependent_algHom_toLinearMap D E L).span_eq_top_of_card_eq_finrank'
    rw [Module.finrank_linearMap_self,AlgHom.card_of_splits D E L (fun x => IsNormalClosure.splits x)]
  let p : (E →ₗ[D] L) →ₗ[L] (ι → L) :=
    { toFun := fun f i => f (v i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hs : Function.Surjective p := by
    intro w
    let b := Basis.span hv
    obtain ⟨g,hg⟩ := (b.constr D w).exists_extend
    refine ⟨g,?_⟩
    funext i
    have hh := DFunLike.congr_fun hg (b i)
    rw [Basis.constr_basis,LinearMap.comp_apply] at hh
    change g (v i) = w i
    simpa only [Submodule.subtype_apply,b,Basis.coe_span_apply] using hh
  have hmap := congrArg (Submodule.map p) ht
  rw [Submodule.map_span,← Set.range_comp,Submodule.map_top,LinearMap.range_eq_top.mpr hs] at hmap
  exact hmap
theorem conjugate_rows (L : Type) [Field L] [Algebra D L] [Module.Finite D L]
    [IsNormalClosure D E L] [DecidableEq ι] (hv : LinearIndependent D v) :
    ∃ f : ι → E →ₐ[D] L, (Matrix.of fun i j => f i (v j)).det ≠ 0 := by
  classical
  let U := Set.range (fun f : E →ₐ[D] L => fun i => f (v i))
  have hU : finrank L (span L U) = Fintype.card ι := by
    rw [show span L U = ⊤ from span_rows L hv,finrank_top,Module.finrank_pi]
  obtain ⟨u,hu,_,hi⟩ := exists_fun_fin_finrank_span_eq L U
  choose f hf using hu
  let e := Fintype.equivFinOfCardEq hU.symm
  refine ⟨f ∘ e,?_⟩
  apply IsUnit.ne_zero
  rw [← Matrix.isUnit_iff_isUnit_det,← Matrix.linearIndependent_row_iff_isUnit]
  have he : (Matrix.of fun i j => (f ∘ e) i (v j)).row = u ∘ e :=
    funext fun i => hf (e i)
  rw [he]
  exact hi.comp e e.injective
theorem with_normal (D E : Type) [Field D] [Field E] [Algebra D E] [Module.Finite D E]
    {Q : Prop} (h : ∀ (L : Type) [Field L] [Algebra D L] [Module.Finite D L]
        [IsNormalClosure D E L], Q) : Q := by
  let L := AlgebraicClosure D
  let : Nonempty (E →ₐ[D] L) := ⟨IsAlgClosed.lift⟩
  exact h (IntermediateField.normalClosure D E L)
end Iris71.Height
end
end

/- IrisCurveMinors -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Submodule Matrix
variable {k D E L ι : Type} [Field k] [Field D] [Field E] [Field L]
variable [Fintype ι] [DecidableEq ι] [Algebra k E] [Algebra k L]
variable [Algebra D E] [Algebra D L]
variable {v : ι → E} {c : ι → D} {i : ι}
theorem delete_independent (hi : c i ≠ 0) (hz : ∑ j, c j • v j = 0)
    (hr : finrank D (span D (Set.range v)) = Fintype.card ι - 1) :
    LinearIndependent D (fun j : {j // j ≠ i} => v j.val) := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i,add_eq_zero_iff_eq_neg] at hz
  let W := span D (Set.range (fun j : {j // j ≠ i} => v j.val))
  have hm : ∀ j, v j ∈ W := by
    intro j
    by_cases hj : j = i
    · subst j
      rw [← inv_smul_smul₀ hi (v i),hz]
      exact W.smul_mem _ (W.neg_mem (W.sum_mem fun l _ => W.smul_mem _
        (subset_span (Set.mem_range_self l))))
    exact subset_span ⟨⟨j,hj⟩,rfl⟩
  have he : W = span D (Set.range v) := by
    refine le_antisymm (span_mono ?_) (span_le.mpr fun _ ⟨j,h⟩ => h ▸ hm j)
    rintro _ ⟨j,rfl⟩
    exact ⟨j.val,rfl⟩
  apply linearIndependent_iff_card_eq_finrank_span.mpr
  change Fintype.card {j // j ≠ i} = finrank D W
  rw [he,hr]
  exact (Fintype.card_subtype_compl (fun j => j = i)).trans
    (congrArg _ (Fintype.card_subtype_eq i))
theorem cramer_mem {W : ι → Submodule k L} {M : Matrix ι ι L} {u y : ι → L}
    (hm : ∀ i j, M i j ∈ W i) (hy : ∀ i, y i ∈ W i) (hu : M *ᵥ u = y) (j : ι) :
    M.det * u j ∈ ∏ i, W i := by
  have hh : M.cramer y = M.det • u := by
    rw [← hu,cramer_eq_adjugate_mulVec,mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec]
  change (M.det • u) j ∈ _
  rw [← hh,cramer_apply]
  apply det_mem
  intro i l
  by_cases hl : l = j
  · rw [hl,updateCol_self];exact hy i
  · rw [updateCol_ne hl];exact hm i l
variable [Algebra k D] [IsScalarTower k D E] [IsScalarTower k D L]
variable [Module.Finite D E] [Module.Finite D L] [Algebra.IsSeparable D E] [IsNormalClosure D E L]
variable {A : Submodule k E} {d : ℕ}
theorem Growth.minors (L : Type) [Field L] [Algebra k L] [Algebra D L] [IsScalarTower k D L]
    [Module.Finite D L] [IsNormalClosure D E L]
    (g : Growth A d) (hi : c i ≠ 0) (hz : ∑ j, c j • v j = 0)
    (hr : finrank D (span D (Set.range v)) = Fintype.card ι - 1) (hv : ∀ j, v j ∈ A) :
    ∃ (B : Submodule k L) (t : L), t ≠ 0 ∧
      Growth B ((Fintype.card ι - 1)*(d*(finrank D L / finrank D E))) ∧
      ∀ j, t*algebraMap D L (c j) ∈ B := by
  obtain ⟨f,hf⟩ := conjugate_rows L (delete_independent hi hz hr)
  let M := Matrix.of (fun u (j : {j // j ≠ i}) => f u (v j.val))
  let W := fun u => A.map ((f u).restrictScalars k).toLinearMap
  let y := fun u => -f u (v i)
  let e := algebraMap D L (c i)
  have he : e ≠ 0 := (map_ne_zero _).mpr hi
  have hw (u : {j // j ≠ i}) (j : ι) : f u (v j) ∈ W u := ⟨_,hv j,rfl⟩
  have hm (u j : {j // j ≠ i}) : M u j ∈ W u := hw u _
  have hu : Fintype.card {j // j ≠ i} = Fintype.card ι - 1 :=
    (Fintype.card_subtype_compl (fun j => j = i)).trans
      (congrArg _ (Fintype.card_subtype_eq i))
  refine ⟨∏ u, W u, M.det*e⁻¹,mul_ne_zero hf (inv_ne_zero he),?_,?_⟩
  · rw [← hu];exact g.conjugate_product f
  intro j
  by_cases hj : j = i
  · rw [hj,mul_assoc,show algebraMap D L (c i) = e from rfl,inv_mul_cancel₀ he,mul_one]
    exact det_mem hm
  let z := fun j : {j // j ≠ i} => e⁻¹ * algebraMap D L (c j.val)
  have hz' : M *ᵥ z = y := by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i,add_comm,add_eq_zero_iff_eq_neg] at hz
    funext u
    have hh := DFunLike.congr_arg (f u) hz
    rw [map_sum,map_neg,map_smul,Algebra.smul_def] at hh
    simp only [Algebra.smul_def,map_mul,AlgHom.commutes] at hh
    rw [mulVec,dotProduct]
    calc
      _ = e⁻¹*∑ l : {j // j ≠ i}, algebraMap D L (c l.val)*f u (v l.val) := by
        rw [Finset.mul_sum];exact Finset.sum_congr rfl fun l _ =>
          show f u (v l.val)*(e⁻¹*algebraMap D L (c l.val)) = _ by ring
      _ = y u := by unfold e;rw [hh,mul_neg,inv_mul_cancel_left₀ he]
  rw [mul_assoc]
  exact cramer_mem hm (fun u => (W u).neg_mem (hw _ _)) hz' ⟨j,hj⟩
end Iris71.Height
end
end

/- IrisCurveEstimate -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Submodule Polynomial Iris71.Descent
variable {k D L ι : Type} [Field k] [Field D] [Field L] [Fintype ι]
variable [Algebra k D] [Algebra k L] [Algebra D L] [IsScalarTower k D L]
variable [Module.Finite D L] {x : D} {a : L} {A : Submodule k L} {d e : ℕ} {P : ι → k[X]}
theorem slope_bound (C n m : ℕ) (h : ∀ u : ℕ, (u+1)*n ≤ u*m+C) : n ≤ m := by
  by_contra! hn
  have hh := h (C+1)
  rw [Nat.succ_mul (C+1)] at hh
  have hm := Nat.mul_le_mul_left (C+1) hn
  rw [Nat.mul_succ] at hm
  omega
theorem Growth.lower (g : Growth A e) (hx : Transcendental k x)
    (h : Ideal.span (Set.range P) = ⊤) (i : ι) (hd : d = (P i).natDegree)
    (hb : ∀ j, (P j).natDegree ≤ d) (ha : a ≠ 0)
    (hm : ∀ j, a*aeval (algebraMap D L x) (P j) ∈ A) :
    d*finrank D L ≤ e := by
  by_cases hp : d = 0
  · simp [hp]
  let s := algebraMap D L x
  let b := Module.finBasis D L
  let V := span k (Set.range b)
  have hv : V.FG := fg_span (Set.finite_range b)
  have hh : Free k s V (finrank D L) := free_basis hx b.linearIndependent
    (fun i => subset_span (Set.mem_range_self _))
  have hw := (seg_fg k s d).mul hv
  obtain ⟨C,hC⟩ := g.bound _ hw
  apply slope_bound C
  intro m
  let q := (m+1)*d
  obtain ⟨v,hv',hv₀⟩ := hh q
  have hl : span k (Set.range v) ≤ V*seg k s q := span_le.mpr fun _ ⟨i,hi⟩ => hi ▸ hv₀ i
  have hm' : span k {a^m} * (V*seg k s q) ≤ A^m*(seg k s d*V) := by
    rw [mul_comm V,← mul_assoc,← mul_assoc]
    exact mul_le.mpr fun _ hy _ hz =>
      mul_mem_mul (tuple_span h i hd (Nat.pos_of_ne_zero hp) hb hm m hy) hz
  let := Module.Finite.iff_fg.mpr (hv.mul (seg_fg k s q))
  let := Module.Finite.iff_fg.mpr ((g.finite.pow m).mul hw)
  have hu := (finrank_mono hm').trans (hC m)
  rw [translate_rank (pow_ne_zero m ha)] at hu
  have hs := (finrank_mono hl).trans hu
  rw [finrank_span_eq_card hv',Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hs
  rw [← Nat.mul_assoc,Nat.mul_comm _ (finrank D L)]
  exact hs
end Iris71.Height
end
end

/- IrisCurveDelta -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Submodule Polynomial Iris71.Descent
variable {k D E ι : Type} [Field k] [Field D] [Field E] [Fintype ι]
variable [Algebra k D] [Algebra k E] [Algebra D E] [IsScalarTower k D E]
variable [Module.Finite D E] [Algebra.IsSeparable D E]
variable {x : D} {d : ℕ} {A : Submodule k E} {c : ι → D} {v : ι → E} {i : ι}
theorem clear_ratio {δ m n d r : ℕ} (hp : 0 < m) (h : δ*m ≤ r*(d*(m/n))) :
    δ*n ≤ r*d := by
  apply Nat.le_of_mul_le_mul_right _ hp
  calc
    _ = δ*m*n := by ring
    _ ≤ r*(d*(m/n))*n := Nat.mul_le_mul_right _ h
    _ = r*d*(m/n*n) := by ring
    _ ≤ r*d*m := Nat.mul_le_mul_left _ (Nat.div_mul_le_self m n)
theorem Growth.delta (g : Growth A d) (hx : Transcendental k x) (hf : Fractions k D x)
    (hi : c i ≠ 0) (hz : ∑ j, c j • v j = 0)
    (hr : finrank D (span D (Set.range v)) = Fintype.card ι - 1) (hv : ∀ j, v j ∈ A) :
    ∃ (a : D) (Q : ι → k[X]) (δ : ℕ), a ≠ 0 ∧
      (∀ j, aeval x (Q j) = a*c j) ∧ (∀ j, (Q j).natDegree ≤ δ) ∧
      δ*finrank D E ≤ (Fintype.card ι - 1)*d := by
  classical
  obtain ⟨a,Q,ha,hp,hQ⟩ := primitive_tuple hx hf hi
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun j => (Q j).natDegree)
    ⟨i,Finset.mem_univ _⟩
  have hb (l : ι) : (Q l).natDegree ≤ (Q j).natDegree := hj l (Finset.mem_univ _)
  refine ⟨a,Q,_,ha,hQ,hb,?_⟩
  apply with_normal D E
  intro L _ _ _ _
  let : Algebra k L := ((algebraMap D L).comp (algebraMap k D)).toAlgebra
  let : IsScalarTower k D L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨B,t,ht,g',hB⟩ := g.minors L hi hz hr hv
  apply clear_ratio (m:=finrank D L) finrank_pos
  apply g'.lower hx hp j rfl hb (a:=t*(algebraMap D L a)⁻¹)
    (mul_ne_zero ht (inv_ne_zero ((map_ne_zero (algebraMap D L)).mpr ha)))
  intro l
  let e := IsScalarTower.toAlgHom k D L
  change t * (e a)⁻¹ * aeval (e x) (Q l) ∈ B
  rw [aeval_algHom_apply,hQ,map_mul,mul_assoc,inv_mul_cancel_left₀ ((map_ne_zero e).mpr ha)]
  exact hB l
end Iris71.Height
end
end

/- IrisCurveSupport -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Height
open Module Submodule Polynomial Iris71.Descent Iris71.Rect
open scoped Polynomial.Bivariate
variable {k D E : Type} [Field k] [Field D] [Field E] [Algebra D E] [Module.Finite D E]
theorem finite_separable {p : ℕ} [CharP D p] (hp : finrank D E < p) : Algebra.IsSeparable D E := by
  constructor
  intro y
  have hi := IsIntegral.of_finite D y
  apply (separable_iff_derivative_ne_zero (minpoly.irreducible hi)).mpr
  intro hz
  let f := minpoly D y
  have hn : 0 < f.natDegree := minpoly.natDegree_pos hi
  have h₀ := congrArg (fun g : D[X] => g.coeff (f.natDegree-1)) hz
  change (derivative f).coeff _ = (0:D[X]).coeff _ at h₀
  rw [coeff_derivative,← Nat.cast_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hn,← leadingCoeff,
    (show f.Monic from minpoly.monic hi),one_mul,coeff_zero] at h₀
  exact ((minpoly.natDegree_le y).trans_lt hp).not_ge
    (Nat.le_of_dvd hn ((CharP.cast_eq_zero_iff D p _).mp h₀))
variable [Algebra k D] [Algebra k E] [IsScalarTower k D E]
variable {x : D} {d w m : ℕ} {A : Submodule k E} {α β : E} {F : D[X][Y]}
theorem Growth.equation [Algebra.IsSeparable D E]
    (g : Growth A m) (hx : Transcendental k x) (hf : Fractions k D x)
    (hF : F ≠ 0) (hg : Iris71.Rect.Grid F d w) (hz : aevalAeval α β F = 0)
    (hr : finrank D (evalGrid D α β d w).range = d*w+d+w)
    (hv : ∀ j, columns α β d w j ∈ A) :
    ∃ (a : D) (Q : ↥(shape d w) → k[X]) (δ : ℕ), a ≠ 0 ∧
      (∀ j, aeval x (Q j) = a*sample d w 0 0 F j) ∧ (∀ j, (Q j).natDegree ≤ δ) ∧
      δ*finrank D E ≤ (d*w+d+w)*m := by
  obtain ⟨i,hi⟩ := hg.has_coeff hF
  have h₁ : Fintype.card ↥(shape d w) - 1 = d*w+d+w := by
    rw [Fintype.card_coe,shape_card,show (w+1)*(d+1)=d*w+d+w+1 by ring,Nat.add_sub_cancel]
  rw [← span_columns,← h₁] at hr
  rw [← h₁]
  exact g.delta hx hf hi ((hg.relation α β).trans hz) hr hv
end Iris71.Height
end
end

/- IrisPair -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Pair
open Module Submodule Polynomial
open scoped Polynomial.Bivariate
variable {k E F : Type} [Field k] [Field E] [Field F] [Algebra k E] [Algebra k F]
variable {α β : E} {x y : F} {e : F →ₐ[k] E}
theorem via (k : Type) [Field k] [Algebra k E] [Module.Finite k E] (α β : E) {Q : Prop}
    (h : ∀ (F : Type) [Field F] [Algebra k F] [Module.Finite k F] (e : F →ₐ[k] E) (x y : F),
      e x = α → e y = β → Algebra.adjoin k ({x,y} : Set F) = ⊤ → Q) : Q := by
  let F := IntermediateField.adjoin k ({α,β} : Set E)
  let x : F := ⟨α,IntermediateField.subset_adjoin k _ (by simp)⟩
  let y : F := ⟨β,IntermediateField.subset_adjoin k _ (by simp)⟩
  let e := F.val
  apply h F e x y rfl rfl
  apply top_unique
  intro z _
  have hz : e z ∈ Algebra.adjoin k ({α,β} : Set E) := by
    rw [← IntermediateField.adjoin_toSubalgebra]
    exact z.property
  have hmap : (Algebra.adjoin k ({x,y} : Set F)).map e = Algebra.adjoin k ({α,β} : Set E) := by
    rw [AlgHom.map_adjoin,Set.image_insert_eq,Set.image_singleton]
    rfl
  rw [← hmap] at hz
  obtain ⟨z',hz',he⟩ := hz
  exact (e.injective he) ▸ hz'
theorem eval_pair (e : F →ₐ[k] E) (x y : F) (p : k[X][Y]) :
    e (aevalAeval x y p) = aevalAeval (e x) (e y) p := by
  have hh : e.comp (aevalAeval x y) = aevalAeval (e x) (e y) := by
    ext <;> simp
  exact DFunLike.congr_fun hh p
theorem rect_spans (e : F →ₐ[k] E) {a j : ℕ} (h : Rect.support k x y a j = ⊤) :
    ∀ z ∈ Algebra.adjoin k ({e x,e y} : Set E), z ∈ Rect.support k (e x) (e y) a j := by
  have hle : Rect.support k x y a j ≤ (Rect.support k (e x) (e y) a j).comap e.toLinearMap := by
    apply span_le.mpr
    rintro _ ⟨i,r,hi,hr,rfl⟩
    exact subset_span ⟨i,r,hi,hr,by simp⟩
  have ht : Algebra.adjoin k ({e x,e y} : Set E) ≤ e.range :=
    Algebra.adjoin_le (by simp [Set.insert_subset_iff,Set.singleton_subset_iff])
  intro z hz
  obtain ⟨w,rfl⟩ := ht hz
  exact hle (show w ∈ Rect.support k x y a j by rw [h];trivial)
theorem plane_spans (e : F →ₐ[k] E) {a j : ℕ} (h : Plane.support k x y a j = ⊤) :
    ∀ z ∈ Algebra.adjoin k ({e x,e y} : Set E), z ∈ Plane.support k (e x) (e y) a j := by
  have hle : Plane.support k x y a j ≤ (Plane.support k (e x) (e y) a j).comap e.toLinearMap := by
    apply span_le.mpr
    rintro _ ⟨i,r,hi,hr,rfl⟩
    exact subset_span ⟨i,r,hi,hr,by simp⟩
  have ht : Algebra.adjoin k ({e x,e y} : Set E) ≤ e.range :=
    Algebra.adjoin_le (by simp [Set.insert_subset_iff,Set.singleton_subset_iff])
  intro z hz
  obtain ⟨w,rfl⟩ := ht hz
  exact hle (show w ∈ Plane.support k x y a j by rw [h];trivial)
theorem seed_degree {P : k[X][Y]} (hp : P ≠ 0) (h : aevalAeval x y P = 0)
    (hz : P.natDegree = 0) :
    (minpoly k x).natDegree ≤ Rect.horizontal P := by
  have he := eq_C_of_natDegree_eq_zero hz
  have hn : P.coeff 0 ≠ 0 := by
    intro ha
    exact hp (he.trans (by rw [ha,map_zero]))
  have ht : aeval x (P.coeff 0) = 0 := by
    rw [he] at h
    simpa using h
  exact (natDegree_le_of_dvd (minpoly.dvd _ _ ht) hn).trans (Rect.horizontal_coeff _ _)
theorem value_degree {P : k[X][Y]} (hp : P ≠ 0) (h : aevalAeval x y P = 0)
    (hz : Rect.horizontal P = 0) :
    (minpoly k y).natDegree ≤ P.natDegree := by
  have h' : aevalAeval y x (Bivariate.swap P) = 0 := by
    rw [Bivariate.aevalAeval_swap,h]
  simpa [Rect.horizontal,Bivariate.swap_swap_apply] using seed_degree (by simpa using hp) h' hz
end Iris71.Pair
end
end

/- IrisGeoTest -/
section
set_option maxHeartbeats 1700000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Physical
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Quartz71.Census (Rectangle)
open MvPolynomial (aeval)
variable {J : Ideal R} {E : Type} [Field E] [Algebra Ω E]
variable {f : R →ₐ[Ω] E} {w : K} {G : Decoders} {Γ t : Finset K} {h : ℕ}
structure Marked (J : Ideal R) (G : Decoders) (w : K) (Γ : Finset K) : Prop where
  prime : J.IsPrime
  size : dim J = 1
  seed : Nonconstant J 3
  value : Nonconstant J 0
  reverse : Nonconstant J 4
  small : lineN J < p7000
  samples : On G w J Γ
  input : ∃ t h, Packet G w t h ∧ 980 ≤ h ∧ h ≤ 5433 ∧ Γ ⊆ t
theorem Marked.nonnegative (h : Marked J G w Γ) :
    0 ≤ lineH J ∧ 0 ≤ lineR J := by
  constructor
  · exact div_nonneg (mixed_nonneg (l:=[«Y»])
      (by simpa [ProperList] using (show Good «Y» from box_good ..)) h.size.le) (by norm_num)
  · exact mixed_nonneg (l:=[T]) (by simpa [ProperList] using (show Good T from box_good ..)) h.size.le
section Pair
variable {D F : Type} [Field D] [Field F] [Algebra D E] [Algebra D F] {x y : F} {b : ℕ}
theorem rectangle_span (e : F →ₐ[D] E) (h : Rect.support D x y b 1000 = ⊤) :
    ∀ p, aeval (R:=D) ![e y,e x,0] p ∈ space D ![e y,e x,0] (Rectangle 1000 b) := by
  have hl : Rect.support D (e x) (e y) b 1000 ≤ space D ![e y,e x,0] (Rectangle 1000 b) := by
    apply span_le.mpr
    rintro z ⟨i,j,hi,hj,rfl⟩
    apply subset_span
    exact ⟨Finsupp.single 0 j+Finsupp.single 1 i,by simp [Rectangle,hj,hi],
      by simp [Physical.value,mul_comm]⟩
  intro p
  apply hl
  apply Pair.rect_spans e h
  have hn : aeval ![e y,e x,0] p ∈ Algebra.adjoin D (Set.range ![e y,e x,0]) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨p,rfl⟩
  refine Algebra.adjoin_le (s:=Set.range ![e y,e x,0]) ?_ hn
  rintro _ ⟨i,rfl⟩
  fin_cases i
  · exact Algebra.subset_adjoin (by simp)
  · exact Algebra.subset_adjoin (by simp)
  · exact zero_mem _
theorem rectangle_span1158 (e : F →ₐ[D] E) (h : Rect.support D x y b 1158 = ⊤) :
    ∀ p, aeval (R:=D) ![e y,e x,0] p ∈ space D ![e y,e x,0] (Rectangle 1158 b) := by
  have hl : Rect.support D (e x) (e y) b 1158 ≤ space D ![e y,e x,0] (Rectangle 1158 b) := by
    apply span_le.mpr
    rintro z ⟨i,j,hi,hj,rfl⟩
    apply subset_span
    exact ⟨Finsupp.single 0 j+Finsupp.single 1 i,by simp [Rectangle,hj,hi],
      by simp [Physical.value,mul_comm]⟩
  intro p
  apply hl
  apply Pair.rect_spans e h
  have hn : aeval ![e y,e x,0] p ∈ Algebra.adjoin D (Set.range ![e y,e x,0]) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨p,rfl⟩
  refine Algebra.adjoin_le (s:=Set.range ![e y,e x,0]) ?_ hn
  rintro _ ⟨i,rfl⟩
  fin_cases i
  · exact Algebra.subset_adjoin (by simp)
  · exact Algebra.subset_adjoin (by simp)
  · exact zero_mem _
end Pair
variable [Algebra (Generic 1) E] [IsScalarTower Ω (Generic 1) E] [Module.Finite (Generic 1) E]
theorem Marked.scalar_price (h : Marked J G w Γ) (hf : Fibre J f)
    (hs : (minpoly (Generic 1) (f (MvPolynomial.X 0))).natDegree ≤ 1001) :
    (Γ.card : ℚ) ≤ 8900*lineH J := by
  obtain ⟨_,_,p,hl,hh,hΓ⟩ := h.input
  exact hf.scalar_price h.size.le h.value h.samples p hl hh hΓ h.small hs
variable {F : Type} [Field F] [Algebra (Generic 1) F] [Module.Finite (Generic 1) F]
variable {x y : F} {e : F →ₐ[Generic 1] E}
theorem Marked.small_price (h : Marked J G w Γ) (hf : Fibre J f)
    (hy : e y = f (MvPolynomial.X 0)) (hs : finrank (Generic 1) F ≤ 1000) :
    (Γ.card : ℚ) ≤ 8900*lineH J := by
  apply h.scalar_price hf
  rw [← hy,minpoly.algHom_eq _ e.injective]
  exact (minpoly.natDegree_le y).trans (hs.trans (by decide))
theorem Marked.rect_price (h : Marked J G w Γ) (hf : Fibre J f)
    (hx : e x = conjugate f w) (hy : e y = f (MvPolynomial.X 0))
    (hs : Rect.support (Generic 1) x y (Rect.breadth 9 (finrank (Generic 1) F) 1000) 1000 = ⊤) :
    let b := Rect.breadth 9 (finrank (Generic 1) F) 1000
    (Γ.card : ℚ) ≤ 8900/1000 * (b*lineR J+1000*lineH J) := by
  intro b
  obtain ⟨h₀,h₁⟩ := h.nonnegative
  have hb : 0 ≤ (b:ℚ)*lineR J := mul_nonneg (Nat.cast_nonneg _) h₁
  by_cases he : b = 0
  · have hn := Census.test.cap (J:=1000) (by decide) (finrank (Generic 1) F)
    change _ ≤ ((b:ℚ)+2)*_ at hn
    rw [he] at hn
    have hh : (finrank (Generic 1) F : ℚ) ≤ 1000 := by norm_num at hn;linarith only [hn]
    linarith only [h.small_price hf hy (by exact_mod_cast hh),hb]
  obtain ⟨_,_,p,hl,hh,hΓ⟩ := h.input
  have hh' := rectangle_span e hs
  rw [hx,hy] at hh'
  have hh'' := hf.rectangle_price h.size.le h.value h.reverse h.samples p hl hh hΓ h.small
    (Nat.pos_of_ne_zero he) hh'
  linarith only [hh'',value_le h.size.le,hb,h₀]
end Iris71.Geo
end
end

/- IrisGeoDelta -/
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Parameter
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Rect
open scoped Polynomial.Bivariate
variable {J : Ideal R} {E : Type} [Field E] [Algebra Ω E]
variable {f : R →ₐ[Ω] E} {w : K} {G : Decoders} {Γ : Finset K}
theorem generic_char (n : ℕ) : CharP (Generic n) p7000 := by
  let g := (algebraMap Ω (Generic n)).comp (algebraMap BaseField Ω)
  constructor
  intro m
  rw [← CharP.cast_eq_zero_iff BaseField p7000 m,← map_eq_zero_iff g g.injective,map_natCast]
theorem rectangular_mem (f : R →ₐ[Ω] E) (w : K) (a j : ℕ) (i : ↥(shape a j)) :
    columns (conjugate f w) (f (MvPolynomial.X 0)) a j i ∈
      (T^a*U^j).map f.toLinearMap := by
  obtain ⟨ha,hj⟩ := mem_shape.mp i.property
  rw [Submodule.map_mul,Submodule.map_pow,Submodule.map_pow]
  apply mul_mem_mul
  · have ht : (1:E) ∈ T.map f.toLinearMap := ⟨_,(box_good ..).1,map_one f⟩
    exact Atlas71.pow_inc ht ha ((T.map f.toLinearMap).pow_mem_pow (conjugate_mem f w) _)
  · have hu : (1:E) ∈ U.map f.toLinearMap := ⟨_,(varied_good _).1,map_one f⟩
    exact Atlas71.pow_inc hu hj ((U.map f.toLinearMap).pow_mem_pow (value_mem f) _)
variable [Algebra (Generic 1) E] [IsScalarTower Ω (Generic 1) E] [Module.Finite (Generic 1) E]
theorem Fibre.rect_growth (hf : Fibre J f) (hd : dim J ≤ 1) (a j : ℕ) :
    ∃ m : ℕ, Growth ((T^a*U^j).map f.toLinearMap) m ∧
      (m:ℚ) ≤ a*lineR J+j*lineH J := by
  let W := T^a*U^j
  have ht : Good T := box_good ..
  have hu : Good U := varied_good _
  have hw : Good W := (ht.pow a).mul (hu.pow j)
  have hh : mixed J [W] = ((symbol J [W]).toNat : ℚ) := by
    have hh := symbol_lower (l:=[W]) (I:=J) (by simpa [ProperList] using hw) hd
    unfold mixed
    rw [← Int.cast_natCast,Int.toNat_of_nonneg hh]
  refine ⟨_,degree_growth hf.vanish hd hf.cover hw hh,?_⟩
  have hl : ProperList ([] : List System) := by simp [ProperList]
  rw [← hh,mixed_mul hl hd (ht.pow _) (hu.pow _),mixed_pow hl hd ht,mixed_pow hl hd hu]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (value_le hd) (Nat.cast_nonneg _))
theorem Marked.delta (h : Marked J G w Γ) (hf : Fibre J f)
    {P : Polynomial (Polynomial (Generic 1))} {a j : ℕ} (hP : P ≠ 0)
    (hg : Iris71.Rect.Grid P a j) (hz : Polynomial.aevalAeval (conjugate f w) (f (MvPolynomial.X 0)) P = 0)
    (hr : finrank (Generic 1) (evalGrid (Generic 1) (conjugate f w) (f (MvPolynomial.X 0)) a j).range =
      a*j+a+j) :
    ∃ (t : Generic 1) (Q : ↥(shape a j) → Polynomial Ω) (δ : ℕ), t ≠ 0 ∧
      (∀ i, Polynomial.aeval (parameter (label w)) (Q i) = t*sample a j 0 0 P i) ∧
      (∀ i, (Q i).natDegree ≤ δ) ∧
      (δ:ℚ)*finrank (Generic 1) E ≤ ((a:ℚ)*j+a+j)*((a:ℚ)*lineR J+j*lineH J) := by
  let : CharP (Generic 1) p7000 := generic_char 1
  have hn := h.small
  rw [hf.degree] at hn
  let : Algebra.IsSeparable (Generic 1) E := finite_separable (p:=p7000) (by exact_mod_cast hn)
  have hfrac : Descent.Fractions Ω (Generic 1) (parameter (label w)) := by
    exact fractions (E:=Generic 1) (label w)
  obtain ⟨m,hm,hm'⟩ := hf.rect_growth h.size.le a j
  obtain ⟨t,Q,δ,ht,hQ,hb,hh⟩ := hm.equation (trans (label w)) hfrac hP hg hz hr
    (rectangular_mem f w a j)
  refine ⟨t,Q,δ,ht,hQ,hb,?_⟩
  exact le_trans (by exact_mod_cast hh)
    (mul_le_mul_of_nonneg_left hm' (show 0 ≤ (a:ℚ)*j+a+j by positivity))
end Iris71.Geo
end
end

/- IrisCurveGraph -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Rect
open Module Submodule Polynomial
open scoped Polynomial.Bivariate
variable {k D E : Type} [Field k] [Field D] [Field E] [Algebra k D] [Algebra k E]
variable {d w δ : ℕ} {F : D[X][Y]} {Q : ↥(shape d w) → k[X]}
theorem specialize_ne (h : Prime F) (hw : 0 < F.natDegree) (a : D) :
    F.map (evalRingHom a) ≠ 0 := by
  intro h₀
  have h₁ : C (Polynomial.X-C a) ∣ F := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro j
    apply dvd_iff_isRoot.mpr
    have hh := congrArg (fun P : D[X] => P.coeff j) h₀
    simpa only [IsRoot.def,coeff_map,coe_evalRingHom,coeff_zero] using hh
  have hn := h.irreducible.dvd_iff.mp h₁
  rcases hn with hu|ha
  · exact not_isUnit_X_sub_C a (isUnit_C.mp hu)
  have hh := natDegree_le_of_dvd ha.dvd (show C (Polynomial.X-C a) ≠ 0 by exact fun h => X_sub_C_ne_zero a (C_eq_zero.mp h))
  rw [natDegree_C] at hh
  exact hw.not_ge hh
def specialize (p : ℕ) (Q : ↥(shape d w) → k[X]) : k[X][Y] :=
  ∑ i, monomial i.val.1 (Q i * (Polynomial.X^p)^i.val.2)
theorem specialize_grid (p : ℕ) (hb : ∀ i, (Q i).natDegree ≤ δ) :
    Grid (specialize p Q) (p*d+δ) w := by
  apply Grid.of_coeff
  intro i j hij
  unfold specialize
  rw [finsetSum_coeff,finsetSum_coeff]
  apply Finset.sum_eq_zero
  rintro ⟨⟨b,a⟩,h⟩ _
  obtain ⟨ha,hb'⟩ := mem_shape.mp h
  by_cases hj : j = b
  · subst b
    rw [coeff_monomial_same]
    apply coeff_eq_zero_of_natDegree_lt
    apply natDegree_mul_le.trans_lt
    rw [← pow_mul,natDegree_X_pow]
    have h₀ := hb ⟨⟨j,a⟩,h⟩
    have h₁ := Nat.mul_le_mul_left p ha
    change (Q ⟨⟨j,a⟩,h⟩).natDegree+p*a < i
    omega
  rw [coeff_monomial_of_ne _ hj,coeff_zero]
theorem specialize_ne_zero (p : ℕ) {a x : D} (hg : Iris71.Rect.Grid F d w) (hF : Prime F)
    (hw : 0 < F.natDegree) (ha : a ≠ 0) (hQ : ∀ j, aeval x (Q j) = a*sample d w 0 0 F j) :
    specialize p Q ≠ 0 := by
  have he : (specialize p Q).map (aeval x).toRingHom =
      C a * F.map (evalRingHom (x^p)) := by
    conv_rhs => rw [← hg.rebuild]
    unfold specialize
    change _ = C a * (∑ j : ↥(shape d w),
      monomial j.val.1 (monomial j.val.2 (sample d w 0 0 F j))).map _
    rw [Polynomial.map_sum,Polynomial.map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_monomial,map_monomial,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
      map_mul,hQ,map_pow,map_pow,aeval_X,coe_evalRingHom,eval_monomial,C_mul_monomial,mul_assoc]
  intro hz
  rw [hz,Polynomial.map_zero] at he
  exact mul_ne_zero (by simpa using ha) (specialize_ne hF hw _) he.symm
theorem specialize_eval (p : ℕ) (Q : ↥(shape d w) → k[X]) (s y : E) :
    aevalAeval s y (specialize p Q) =
      ∑ i, aeval s (Q i) * ((s^p)^i.val.2 * y^i.val.1) := by
  unfold specialize
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← C_mul_X_pow_eq_monomial]
  simp [mul_assoc]
end Iris71.Rect
end
end

/- IrisGeoGraph -/
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Atlas71.Multi Koala73.Geometry Iris71.Parameter
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Soft.Twist (σ)
open Rect MvPolynomial
variable {J : Ideal R} {E : Type} [Field E] [Algebra Ω E]
variable {f : R →ₐ[Ω] E} {w : K} {G : Decoders} {Γ : Finset K}
variable {d u : ℕ}
def genericLaw (w : K) (Q : ↥(shape d u) → Polynomial Ω) : R :=
  ∑ i, Polynomial.aeval (MvPolynomial.X 3 + C (label w)) (Q i) *
    ((MvPolynomial.X 4 + C (label (σ w)))^i.val.2 * MvPolynomial.X 0 ^ i.val.1)
theorem mappedLaw (f : R →ₐ[Ω] E) (w : K) (Q : ↥(shape d u) → Polynomial Ω) :
    f (genericLaw w Q) =
      ∑ i, Polynomial.aeval (f (MvPolynomial.X 3)+algebraMap Ω E (label w)) (Q i) *
        columns (conjugate f w) (f (MvPolynomial.X 0)) d u i := by
  rw [genericLaw,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,map_mul,map_pow,map_pow,map_add,← Polynomial.aeval_algHom_apply,map_add]
  simp only [columns,conjugate,show ∀ c, f (C c) = algebraMap Ω E c from fun _ => f.commutes _]
theorem sampleLaw (w z : K) (Q : ↥(shape d u) → Polynomial Ω) (G : Decoders) :
    aeval (point G w z) (genericLaw w Q) =
      Polynomial.aevalAeval (label z) (point G w z 0) (specialize p7000 Q) := by
  rw [mappedLaw,specialize_eval]
  have hh : label (σ z) = label z ^ p7000 := map_pow label z p7000
  simp only [aeval_X,columns,conjugate,third,fourth,Algebra.algebraMap_self_apply,
    sub_add_cancel,hh]
variable [Algebra (Generic 1) E] [IsScalarTower Ω (Generic 1) E]
theorem Fibre.member (hf : Fibre J f) (P : Polynomial (Polynomial (Generic 1)))
    (hg : Iris71.Rect.Grid P d u) (hz : Polynomial.aevalAeval (conjugate f w) (f (MvPolynomial.X 0)) P = 0)
    {t : Generic 1} {Q : ↥(shape d u) → Polynomial Ω}
    (hQ : ∀ i, Polynomial.aeval (parameter (label w)) (Q i) = t*sample d u 0 0 P i) :
    genericLaw w Q ∈ J := by
  let e := IsScalarTower.toAlgHom Ω (Generic 1) E
  have hx : f (MvPolynomial.X 3)+algebraMap Ω E (label w) = e (parameter (label w)) := by
    rw [hf.seed]
    exact (src_eq (label w)).symm
  rw [hf.vanish,mappedLaw,hx]
  have hh := hg.relation (conjugate f w) (f (MvPolynomial.X 0))
  rw [hz] at hh
  conv_rhs => rw [← smul_zero t,← hh,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Polynomial.aeval_algHom_apply,hQ,← mul_smul,Algebra.smul_def]
  rfl
end Iris71.Geo
end
end

/- IrisCurveTransfer -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Rect
open Module Submodule Polynomial
open scoped Polynomial.Bivariate
variable {k L E : Type} [Field k] [Field L] [Field E] [Algebra k E]
variable {d w : ℕ} {F : E[X][Y]}
theorem Grid.transfer (e : k ≃+* L) (h : Iris71.Rect.Grid F d w) (hF : F ≠ 0) :
    ∃ c : ↥(shape d w) → L, (∃ i, c i ≠ 0) ∧
      ∀ s y : k, aevalAeval (algebraMap k E s) (algebraMap k E y) F = 0 →
        ∑ j, c j * ((e s)^j.val.2 * (e y)^j.val.1) = 0 := by
  obtain ⟨i,hi⟩ := h.has_coeff hF
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero k hi
  refine ⟨fun j => e (f (sample d w 0 0 F j)),⟨i,(_root_.map_ne_zero _).mpr hf⟩,?_⟩
  intro s y hz
  have he : ∑ j, (s^j.val.2*y^j.val.1) • sample d w 0 0 F j = 0 := by
    rw [← hz,← h.relation]
    apply Finset.sum_congr rfl
    intro j _
    rw [Algebra.smul_def,map_mul,map_pow,map_pow,columns,smul_eq_mul,mul_comm]
  have hh := DFunLike.congr_arg e (DFunLike.congr_arg f he)
  simp only [map_sum,map_smul,smul_eq_mul,map_mul,map_pow,map_zero] at hh
  rw [← hh]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
theorem linear_eval {c : ↥(shape d 1) → L} (s y : L) :
    y * ((build d 1 c).coeff 1).eval s + ((build d 1 c).coeff 0).eval s =
      ∑ j, c j * (s^j.val.2 * y^j.val.1) := by
  change y * ((∑ j : ↥(shape d 1), monomial j.val.1 (monomial j.val.2 (c j))).coeff 1).eval s +
    ((∑ j : ↥(shape d 1), monomial j.val.1 (monomial j.val.2 (c j))).coeff 0).eval s = _
  rw [finsetSum_coeff,finsetSum_coeff,eval_finsetSum,eval_finsetSum,
    Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨⟨j,i⟩,hi⟩ _
  have h := (mem_shape.mp hi).2
  rcases show j=0 ∨ j=1 by omega with rfl | rfl <;>
    simp [coeff_monomial,eval_monomial]
  ring
theorem linear_ne {c : ↥(shape d 1) → L} (hc : ∃ i, c i ≠ 0) :
    (build d 1 c).coeff 1 ≠ 0 ∨ (build d 1 c).coeff 0 ≠ 0 := by
  obtain ⟨⟨⟨j,i⟩,hi⟩,hn⟩ := hc
  rw [← build_coeff c hi] at hn
  have h := (mem_shape.mp hi).2
  rcases show j=1 ∨ j=0 by omega with rfl | rfl
  · exact .inl (fun hz => hn (by rw [hz,coeff_zero]))
  · exact .inr (fun hz => hn (by rw [hz,coeff_zero]))
end Iris71.Rect
end
end

/- IrisCurvePack -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Rect
open MvPolynomial
variable {L : Type} [Field L] {d w : ℕ}
def indices (i : ↥(shape d w)) : Fin 4 →₀ ℕ := Finsupp.single 3 i.val.2 + Finsupp.single 0 i.val.1
theorem inject_indices (d w : ℕ) : Function.Injective (indices (d:=d) (w:=w)) := by
  rintro ⟨⟨u,v⟩,_⟩ ⟨⟨u',v'⟩,_⟩ he
  have hu := DFunLike.congr_fun he 0
  have hv := DFunLike.congr_fun he 3
  simp [indices] at hu hv
  subst u'
  subst v'
  rfl
def pack (c : ↥(shape d w) → L) : MvPolynomial (Fin 4) L :=
  ∑ i, monomial (indices i) (c i)
variable {c : ↥(shape d w) → L}
theorem pack_ne (hc : ∃ i, c i ≠ 0) : pack c ≠ 0 := by
  obtain ⟨i,hi⟩ := hc
  intro hz
  have hh := congrArg (fun P : MvPolynomial (Fin 4) L => P.coeff (indices i)) hz
  simp only [pack,coeff_sum,coeff_monomial,(inject_indices d w).eq_iff,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true] at hh
  exact hi hh
theorem pack_support {m : Fin 4 →₀ ℕ} (h : m ∈ (pack c).support) :
    ∃ i : ↥(shape d w), indices i = m := by
  by_contra! hn
  apply mem_support_iff.mp h
  simp only [pack,coeff_sum,coeff_monomial,hn,ite_false,Finset.sum_const_zero]
theorem pack_degree (c : ↥(shape d w) → L) :
    (pack c).degreeOf 0 ≤ w ∧ (pack c).degreeOf 1 = 0 ∧
    (pack c).degreeOf 2 = 0 ∧ (pack c).degreeOf 3 ≤ d := by
  rw [← Nat.le_zero,← Nat.le_zero]
  refine ⟨degreeOf_le_iff.mpr ?_,degreeOf_le_iff.mpr ?_,degreeOf_le_iff.mpr ?_,degreeOf_le_iff.mpr ?_⟩
  all_goals
    intro m hm
    obtain ⟨⟨⟨j,i⟩,hi⟩,rfl⟩ := pack_support hm
    obtain ⟨h₀,h₁⟩ := mem_shape.mp hi
    simp [indices,h₀,h₁]
theorem pack_eval (c : ↥(shape d w) → L) (v : Fin 4 → L) :
    eval v (pack c) = ∑ j, c j * ((v 3)^j.val.2 * (v 0)^j.val.1) := by
  rw [pack,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [indices,monomial_add_single,← C_mul_X_pow_eq_monomial,map_mul,map_mul,map_pow,
    map_pow,eval_C,eval_X,eval_X,mul_assoc]
end Iris71.Rect
end
end
end

section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisGeoValue -/
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Rect
open Quartz71 (physical seed XField)
open Quartz71.Curve (toBase_point scalarPoint point4 value)
open Bezoutian3Cap7000 (baseFieldEquivRatFunc)
open scoped Polynomial.Bivariate
variable {w : K} {G : Decoders} {Γ t : Finset K} {h d u : ℕ}
theorem to_labels {P : Polynomial (Polynomial Ω)} (hP : P ≠ 0) (hg : Iris71.Rect.Grid P d u)
    (hv : ∀ z ∈ Γ, Polynomial.aevalAeval (label z) (point G w z 0) P = 0) :
    ∃ c : ↥(shape d u) → XField, (∃ i, c i ≠ 0) ∧ ∀ z ∈ Γ,
      ∑ j, c j * ((seed z)^j.val.2 * (physical (G z))^j.val.1) = 0 := by
  obtain ⟨c,hc,h⟩ := hg.transfer baseFieldEquivRatFunc.toRingEquiv hP
  refine ⟨c,hc,?_⟩
  intro z hz
  have hh := h (point4 value G z 3) (point4 value G z 0) (hv z hz)
  have ht (i : Fin 4) : baseFieldEquivRatFunc.toRingEquiv (point4 value G z i) =
      scalarPoint G z i := by
    rw [← toBase_point];exact baseFieldEquivRatFunc.apply_symm_apply _
  simp only [ht] at hh
  exact hh
theorem law_le {n u d : ℕ} (hu : 2 ≤ u)
    (hn : 10000 * n ≤ 10000 * u + 10000 * d + 89000 * (u-1) * d) :
    (n:ℚ) ≤ 89/10*u*d+u := by
  have hh : (10000:ℚ)*n ≤ 10000*u+10000*d+89000*((u:ℚ)-1)*d := by
    have hh : (10000:ℚ)*n ≤ 10000*u+10000*d+89000*((u-1:ℕ):ℚ)*d := by exact_mod_cast hn
    rwa [Nat.cast_sub (show 1 ≤ u by omega),Nat.cast_one] at hh
  linarith only [hh,show (0:ℚ) ≤ d from Nat.cast_nonneg _]
theorem Packet.value_price (p : Packet G w t h) (hl : 980 ≤ h) (hh : h ≤ 5433)
    (hΓ : Γ ⊆ t) {P : Polynomial (Polynomial Ω)} (hP : P ≠ 0) (hg : Iris71.Rect.Grid P d u)
    (hd : 1 ≤ d) (hu : 1 ≤ u) (ht : u ≤ 448)
    (hv : ∀ z ∈ Γ, Polynomial.aevalAeval (label z) (point G w z 0) P = 0) :
    (Γ.card:ℚ) ≤ 89/10*u*d+u := by
  obtain ⟨r,B,V,F,a,hI,_⟩ := p.input hl hh
  obtain ⟨c,hc,h⟩ := to_labels hP hg hv
  rcases eq_or_lt_of_le hu with he|he
  · subst u
    have hd' := (build_grid c).1
    have hn := hI.linear_value hΓ hd ((horizontal_coeff _ 1).trans hd')
      ((horizontal_coeff _ 0).trans hd') (linear_ne hc)
      (fun z hz => (linear_eval (c:=c) _ _).trans (h z hz))
    have h₁ : (Γ.card:ℚ) < 7*d := by exact_mod_cast hn
    rw [Nat.cast_one]
    linarith only [h₁,show (0:ℚ) ≤ d from Nat.cast_nonneg _]
  · obtain ⟨h₀,h₁,h₂,h₃⟩ := pack_degree c
    apply law_le he
    apply hI.scalar_small hΓ (pack_ne hc) h₁ h₂ h₀ h₃ he ht
    intro z hz
    rw [pack_eval]
    exact h z hz
end Iris71.Geo
end
end

/- IrisPairRank -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Pair
open Module Submodule Polynomial
variable {k E F : Type} [Field k] [Field E] [Field F] [Algebra k E] [Algebra k F]
theorem rank_grid (e : F →ₐ[k] E) (x y : F) (a b : ℕ) :
    finrank k (Rect.evalGrid k (e x) (e y) a b).range = finrank k (Rect.evalGrid k x y a b).range := by
  have he : Rect.evalGrid k (e x) (e y) a b = e.toLinearMap.comp (Rect.evalGrid k x y a b) := by
    apply LinearMap.ext
    intro p
    exact (eval_pair e x y _).symm
  rw [he,LinearMap.range_comp]
  exact (Submodule.equivMapOfInjective e.toLinearMap e.injective _).finrank_eq.symm
theorem minpoly_shift [Module.Finite k E] (x : E) (c : k) :
    (minpoly k (x+algebraMap k E c)).natDegree = (minpoly k x).natDegree := by
  have h : IntermediateField.adjoin k ({x+algebraMap k E c} : Set E) =
      IntermediateField.adjoin k ({x} : Set E) := by
    apply le_antisymm
    · apply IntermediateField.adjoin_le_iff.mpr
      apply Set.singleton_subset_iff.mpr
      exact add_mem (IntermediateField.subset_adjoin k _ (by simp)) (IntermediateField.algebraMap_mem _ _)
    · apply IntermediateField.adjoin_le_iff.mpr
      apply Set.singleton_subset_iff.mpr
      let A := IntermediateField.adjoin k ({x+algebraMap k E c} : Set E)
      have hx : x + algebraMap k E c ∈ A := IntermediateField.subset_adjoin k _ (by simp)
      change x ∈ A
      simpa using A.sub_mem hx (A.algebraMap_mem c)
  rw [← IntermediateField.adjoin.finrank (IsIntegral.of_finite k (x+algebraMap k E c)),
    ← IntermediateField.adjoin.finrank (IsIntegral.of_finite k x),h]
end Iris71.Pair
namespace Iris71.Census
variable {n m u n' H : ℚ}
theorem bill_mono (h : m ≤ n) : bill u m n' H ≤ bill u n n' H := by
  have hm : 0 ≤ μ u := (μ_pos _).le
  unfold bill error
  linarith only [h,mul_le_mul_of_nonneg_left h (mul_nonneg hm p_pos.le)]
end Iris71.Census
end
end

/- IrisGeoBilling -/
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Atlas71.Multi Koala73.Geometry Polynomial
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Rect
open scoped Polynomial.Bivariate
open Soft.Twist (σ)
variable {J : Ideal R} {E : Type} [Field E] [Algebra Ω E]
variable {f : R →ₐ[Ω] E} {w : K} {G : Decoders} {Γ : Finset K}
variable [Algebra (Generic 1) E] [IsScalarTower Ω (Generic 1) E] [Module.Finite (Generic 1) E]
def RelationPrice (k : Type) [Field k] [Algebra k E] (x y : E) (n' H N : ℚ) : Prop :=
  ∀ P : (Polynomial (Polynomial k)), Prime P → aevalAeval x y P = 0 →
    0 < P.natDegree → P.natDegree ≤ 111 → 0 < horizontal P →
    finrank k (evalGrid k x y (horizontal P) P.natDegree).range =
      horizontal P*P.natDegree+horizontal P+P.natDegree →
    ∃ δ : ℚ, 0 ≤ δ ∧ δ*finrank k E ≤
      ((horizontal P : ℚ)*P.natDegree+horizontal P+P.natDegree)*
        ((horizontal P : ℚ)*n'+(P.natDegree : ℚ)*H) ∧
      N ≤ 89/10*P.natDegree*(Census.p*horizontal P+δ)+P.natDegree
theorem conjugate_degree (f : R →ₐ[Ω] E) (w : K) :
    (minpoly (Generic 1) (conjugate f w)).natDegree =
      (minpoly (Generic 1) (f (MvPolynomial.X 4))).natDegree := by
  rw [conjugate,IsScalarTower.algebraMap_apply Ω (Generic 1) E]
  exact Pair.minpoly_shift ..
variable {F : Type} [Field F] [Algebra (Generic 1) F] [Module.Finite (Generic 1) F]
variable {x y : F} {e : F →ₐ[Generic 1] E}
variable {u : ℚ}
theorem Marked.receipt (h : Marked J G w Γ) (hf : Fibre J f)
    (hx : e x = conjugate f w) (hy : e y = f (MvPolynomial.X 0))
    (hg : Algebra.adjoin (Generic 1) ({x,y} : Set F) = ⊤)
    (hd : lineR J < (p7000:ℚ)*lineN J)
    (hr : RelationPrice (Generic 1) (conjugate f w) (f (MvPolynomial.X 0))
      (lineR J) (lineH J) Γ.card) :
    Census.Receipt (Generic 1) x y (lineR J) (lineH J) Γ.card := by
  refine ⟨hg,h.small_price hf hy,?_,h.rect_price hf hx hy,?_,?_⟩
  · intro P hp he hz _ hle
    apply h.scalar_price hf
    rw [← hy,minpoly.algHom_eq _ e.injective]
    exact (Pair.value_degree hp.ne_zero he hz).trans (hle.trans (by decide))
  · intro P hp he hz
    left
    have hl := (hf.seed_price h.size.le h.samples).resolve_right (not_le.mpr hd)
    have ha : (minpoly (Generic 1) (f (MvPolynomial.X 4))).natDegree ≤ horizontal P := by
      rw [← conjugate_degree f w,← hx,minpoly.algHom_eq _ e.injective]
      exact Pair.seed_degree hp.ne_zero he hz
    have ha' : ((minpoly (Generic 1) (f (MvPolynomial.X 4))).natDegree : ℚ) ≤ horizontal P :=
      Nat.cast_le.mpr ha
    change (Γ.card : ℚ) ≤ lineR J + Census.p*_ at hl
    linarith only [hl,mul_le_mul_of_nonneg_left ha' Census.p_pos.le]
  · intro P hp he hj ha hn hg
    have hj' : P.natDegree ≤ 111 := by
      have ht := hn.vertical
      have hu : (P.natDegree : ℚ) < 112 := by linarith only [ht]
      exact Nat.le_of_lt_succ (by exact_mod_cast hu)
    rw [← hx,← hy] at hr
    obtain ⟨δ,hδ,h₁,h₂⟩ := hr P hp (by rw [← Pair.eval_pair e,he,map_zero]) hj hj' ha
      (by rw [Pair.rank_grid e];exact hg)
    have hm : finrank (Generic 1) F ≤ finrank (Generic 1) E :=
      LinearMap.finrank_le_finrank_of_injective (f:=e.toLinearMap) e.injective
    exact ⟨δ,(mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) hδ).trans h₁,h₂⟩
theorem Marked.bound (h : Marked J G w Γ) (hf : Fibre J f)
    (hc : Census.Caps u (lineN J) (lineR J) (lineH J))
    (hr : RelationPrice (Generic 1) (conjugate f w) (f (MvPolynomial.X 0))
      (lineR J) (lineH J) Γ.card) :
    (Γ.card : ℚ) ≤ Census.bill u (lineN J) (lineR J) (lineH J) := by
  rcases lt_or_ge (lineR J) ((p7000:ℚ)*lineN J) with hd|hd
  · apply Pair.via (Generic 1) (conjugate f w) (f (MvPolynomial.X 0))
    intro F _ _ _ e x y hx hy hg
    have hm : (finrank (Generic 1) F : ℚ) ≤ lineN J := by
      rw [hf.degree]
      exact Nat.cast_le.mpr (LinearMap.finrank_le_finrank_of_injective
        (f:=e.toLinearMap) e.injective)
    apply le_trans _ (Census.bill_mono hm)
    apply (h.receipt hf hx hy hg hd hr).bound
    exact ⟨hc.time,Nat.cast_pos.mpr finrank_pos,hc.reverse,hc.height,hc.cap⟩
  · have hn : (finrank (Generic 1) E : ℚ) ≤ 1000 := by
      have hh := (mul_le_mul_of_nonneg_right hc.time hc.reverse).trans hc.cap
      rw [hf.degree] at hd
      unfold Census.p at hh
      norm_num [p7000] at hd
      linarith only [hd,hh]
    exact (h.small_price hf (e:=AlgHom.id (Generic 1) E) (y:=f (MvPolynomial.X 0)) rfl
      (by exact_mod_cast hn)).trans hc.value
end Iris71.Geo
end
end

/- IrisGeoCensus -/
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Atlas71.Multi Koala73.Geometry
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Rect
variable {J : Ideal R} {E : Type} [Field E] [Algebra Ω E]
variable {f : R →ₐ[Ω] E} {w : K} {G : Decoders} {Γ : Finset K}
variable [Algebra (Generic 1) E] [IsScalarTower Ω (Generic 1) E] [Module.Finite (Generic 1) E]
theorem Marked.relation (h : Marked J G w Γ) (hf : Fibre J f) :
    RelationPrice (Generic 1) (conjugate f w) (f (MvPolynomial.X 0))
      (lineR J) (lineH J) Γ.card := by
  intro P hP hz hj hj' ha hr
  have hg : Iris71.Rect.Grid P (horizontal P) P.natDegree := ⟨le_rfl,le_rfl⟩
  obtain ⟨t,Q,δ,ht,hQ,hb,hh⟩ := h.delta hf hP.ne_zero hg hz hr
  refine ⟨δ,Nat.cast_nonneg _,hh,?_⟩
  have hn := specialize_ne_zero p7000 hg hP hj ht hQ
  have hm := hf.member P hg hz hQ
  obtain ⟨_,_,p,hl,hh,hΓ⟩ := h.input
  have he : 1 ≤ p7000 * horizontal P + δ :=
    le_trans (Nat.mul_pos (by decide) ha) (Nat.le_add_right _ _)
  have hv := p.value_price hl hh hΓ hn (specialize_grid _ hb) he hj (hj'.trans (by decide))
    (fun z hz => (sampleLaw w z Q G).symm.trans (h.samples z hz _ hm))
  rw [Nat.cast_add,Nat.cast_mul,show (p7000:ℚ) = Census.p by norm_num [p7000,Census.p]] at hv
  exact hv
theorem Marked.census (h : Marked J G w Γ) {u : ℚ}
    (hc : Census.Caps u (lineN J) (lineR J) (lineH J)) :
    (Γ.card : ℚ) ≤ Census.bill u (lineN J) (lineR J) (lineH J) := by
  apply via_line h.prime h.size h.seed
  intro E _ _ _ _ _ f hf
  exact h.bound hf hc (h.relation hf)
end Iris71.Geo
end
end

/- AtlasPanel71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
theorem step_size (hn : middle ≤ τ) : 57/10000 ≤ τ-start := by
  unfold middle start at *
  norm_num [Dual.val,Dual.unit,Certificate.rat] at hn ⊢
  linarith
theorem Schedule.upper (sd : Schedule p c E) (hm : τ ≤ stopAt) : τ-start ≤ childCap (val p.gap) := by
  refine le_min ?_ ((sub_le_sub hm (le_refl start)).trans (by norm_num [start,stopAt,Dual.val,Dual.unit,Certificate.rat]))
  refine (sub_le_sub hm (le_refl start)).trans (le_trans ?_ sd.first)
  norm_num [start,stopAt,Dual.val,Dual.unit,Certificate.rat]
theorem Survey.individual (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (l : Pane) (hf : Focus N l.π fourSlots (rest l.o limits) (unitC C) 4 tab)
    (hp : Child J k) (hl : Later N C J k start (val p.gap) Dual.gap (τ-start))
    (hm : τ ≤ stopAt) (hn : middle ≤ τ) :
    l.payment E Dual.gap (τ-start) J k ≤ (8477/200) := by
  have hh := l.pressure (U₀:=univ (α:=Unit)) (M:=fun _ => J) (d₀:=fun _ => k)
    (t:=fun _ => τ-start) ss.weights ss.scale ss.recipe.gap Dual.gap_pos.le hf
    (fun _ _ _ _ _ => Subsingleton.elim ..) (fun _ _ => hp) (fun _ _ => hl)
    (fun _ _ => le_trans (by norm_num) (step_size hn)) (fun _ _ => sd.upper hm)
  apply sd.cap (rows:=tab)
  simpa only [sum_const,card_univ,Fintype.card_unit,one_smul] using hh
theorem Survey.sizes (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (hp : Surface J) (hl : Later N C J 1 start (val p.gap) Dual.gap (τ-start))
    (hm : τ ≤ stopAt) (hn : middle ≤ τ) :
    surfaceJ J ≤ 3490000 ∧ surfaceN J < p7000 := by
  have h := ss.individual sd secondPane ss.right (.inr ⟨rfl,hp⟩) hl hm hn
  change (τ-start)*((surfaceJ J+Dual.A*surfaceN J)/(4*Dual.A*Dual.V*E)) ≤ (8477/200) at h
  rw [← mul_div_assoc,div_le_iff₀ (show 0 < 4*Dual.A*Dual.V*E by
    have := Dual.A_pos;have := Dual.V_pos;have := ss.scale.large;positivity)] at h
  have hj : 0 ≤ surfaceJ J := secondPane.surf_nn hp
  have hz : 0 ≤ surfaceN J := mixed_nonneg seeds_proper hp.size.le
  have h' := (mul_le_mul_of_nonneg_right (step_size hn)
    (add_nonneg hj (mul_nonneg Dual.A_pos.le hz))).trans h
  have he := sd.high
  norm_num [Dual.A,Dual.V,Dual.E₁,p7000] at h' he ⊢
  constructor <;> linarith only [hj,hz,h',he]
theorem Survey.panel (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (hp : Surface J) (hl : Later N C J 1 start (val p.gap) Dual.gap (τ-start))
    (hm : τ ≤ stopAt) (hn : middle < τ)
    (hg : On g w₀ J Γ') (pk : Packet g w₀ Γ h) (ht : Tuning c h) (hΓ : Γ' ⊆ Γ) :
    Panel J c g w₀ Γ' := by
  obtain ⟨hj,hz⟩ := ss.sizes sd hp hl hm hn.le
  exact hp.panel (ss.reading sd hp hl hm hn) hj hz hg pk ht hΓ sd.price sd.high hn
end Iris71.Geo
end
end

/- AtlasLine71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
def lastAt : ℚ := 9/20000
def timeL (τ : ℚ) := τ-lastAt
theorem timeL_eq (τ : ℚ) : timeL τ = τ-start+Dual.gap := by
  norm_num [timeL,lastAt,start,Dual.val,Dual.unit,Certificate.rat,Dual.gap]
  ring
theorem timeL_lo (hn : middle ≤ τ) : 155/20000 ≤ timeL τ := by
  rw [timeL_eq,Dual.gap]
  linarith only [step_size hn]
theorem line_capacity (l : Pane) (he : 0 < E)
    (hc : l.payment E Dual.gap (τ-start) P 0 ≤ (8477/200)) :
    timeL τ * l.count P * Dual.gap ≤ (8477/200)*(4*l.β*Dual.V*E)*E := by
  have hh := l.β_pos
  have hv := Dual.V_pos
  change (τ-start+Dual.gap)*Dual.gap*(l.count P/(4*l.β*Dual.V*E^2)) ≤ (8477/200) at hc
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at hc
  rw [timeL_eq]
  linarith only [hc]
theorem Survey.line_caps (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (hp : Line J) (hl : Later N C J 0 start (val p.gap) Dual.gap (τ-start))
    (hm : τ ≤ stopAt) (hn : middle ≤ τ) :
    lineN J < p7000 ∧ Census.Caps (timeL τ) (lineN J) (lineR J) (lineH J) := by
  have q : Child J 0 := .inl ⟨rfl,hp⟩
  have h₁ := line_capacity firstPane ss.scale.large (ss.individual sd firstPane ss.left q hl hm hn)
  have h₂ := line_capacity secondPane ss.scale.large (ss.individual sd secondPane ss.right q hl hm hn)
  have hleft : timeL τ*lineN J ≤ 15/2000*Census.p :=
    le_of_mul_le_mul_right (h₁.trans sd.frame.forward) Dual.gap_pos
  have hright : timeL τ*lineR J ≤ 551/10000*Census.p :=
    le_of_mul_le_mul_right (h₂.trans sd.frame.cap) Dual.gap_pos
  have he : 0 < lineN J := lt_of_lt_of_le (by norm_num) (lineN_pos hp.prime hp.size hp.seed)
  have hr : 0 ≤ lineR J := mixed_nonneg (l:=[T]) (by simpa [ProperList] using T_good) hp.size.le
  refine ⟨?_,timeL_lo hn,he,hr,lineH_nn hp.size.le,hright⟩
  have hh := (mul_le_mul_of_nonneg_right (timeL_lo hn) he.le).trans hleft
  norm_num [Census.p,p7000] at hh ⊢
  linarith only [hh]
def curveSheet (J : Ideal R) (hd : dim J ≤ 1) (τ N : ℚ) : Dual.Curve :=
  ⟨Dual.main (timeL τ) (lineN J) (lineR J) (lineH J) N, lineN J, le_max_left _ _, lineN_nn hd⟩
def curveLoss (J : Ideal R) (τ : ℚ) :=
  Census.error (timeL τ) (lineN J) (lineR J) (lineH J)
theorem curve_count (J : Ideal R) (hd : dim J ≤ 1) (τ N : ℚ) :
    N ≤ (curveSheet J hd τ N).N*Census.scale + curveLoss J τ := by
  rw [← sub_le_iff_le_add]
  exact (div_le_iff₀ Census.scale_pos).mp (le_max_right (0:ℚ) ((N-curveLoss J τ)/Census.scale))
theorem Survey.curve (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (hp : Line J) (hl : Later N C J 0 start (val p.gap) Dual.gap (τ-start))
    (hm : τ ≤ stopAt) (hn : middle ≤ τ)
    (hg : On g w₀ J Γ') (pk : Packet g w₀ Γ h) (ht : Tuning c h) (hΓ : Γ' ⊆ Γ) :
    (curveSheet J hp.size.le τ Γ'.card).Main τ := by
  obtain ⟨hj,hz⟩ := ss.line_caps sd hp hl hm hn
  have ht' : Marked J g w₀ Γ' := ⟨hp.prime,hp.size,hp.seed,hp.value,hp.other,hj,hg,
    Γ,h,pk,ht.low,ht.high,hΓ⟩
  apply max_le
  · exact div_nonneg (mul_nonneg (mul_nonneg (Census.μ_pos _).le Census.p_pos.le) hz.degree.le)
      Census.scale_pos.le
  apply div_le_div_of_nonneg_right _ Census.scale_pos.le
  exact sub_le_iff_le_add.mpr (ht'.census hz)
end Iris71.Geo
end
end

/- AtlasSpace71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Koala73.Geometry
open scoped Classical
variable {σ K τ F ι : Type} [Field K] [Field F] [Algebra K F] [Fintype σ] [Fintype τ]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
variable {J P : Ideal (MvPolynomial τ F)}
variable {D E : Submodule F (MvPolynomial τ F)}
variable {n m r j t : ℕ}
variable {U : Finset ι} {T : ι → JetTest τ F}
variable {v : ℕ → ι → ℚ} {c b : ℕ → ℚ} {d : ℕ → ℕ}
variable {Λ W : ℚ} {N : Net K σ} {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable {z : ι → ℚ} {low : ι → ℕ → ℚ}
variable {q : ι → ℚ} {k : ι → ℕ} {a x : ℚ} {y : ℕ → ℚ} {l : ℕ}
variable {L : ι → Ideal (MvPolynomial τ F)}
variable {u S s «Z» B₀ R : ℚ} {κ : Type} [Fintype κ] {e : (Fin 3 ⊕ κ) ≃ τ}
variable {lim : κ → ℕ} {ℓ : ι → ℚ}
variable [Infinite F]
variable {μ : ℚ} {rows : Iris71.Layers μ}
theorem Focus.bottom (h : Focus N π e lim Λ n rows) :
    μ ≤ height N π Λ ⊥ := by
  have hh : rows.Width (Iris71.strip 1 0) (height N π Λ ⊥) := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) h.clock.unit.le,?_⟩
    intro i hi hr
    rw [Iris71.strip,Nat.cast_zero,zero_div] at hr
    obtain ⟨t,d,ht,he,hq⟩ := h.layer _ hi hr
    rw [←he]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Stage.high hq.stage ht)) h.clock.unit.le
  simpa using rows.integrate (N:=1) (by decide) (x:=fun _ => height N π Λ ⊥)
    (fun j hj => by have : j=0 := by omega
                    subst j;exact hh)
theorem Focus.full (h : Focus N π e lim Λ n rows) (hm : 0 < μ) :
    (0:ℚ) < spaceMass n lim ∧ Fintype.card τ = n ∧
    deg ⊥ (paddedBox e F lim) = (spaceMass n lim:ℚ) := by
  have hr := (mul_pos hm rows.pos).trans_le rows.total
  have he : ∃ i ∈ range rows.n, 0 < rows.R i := by
    by_contra! hn
    exact hr.not_ge (sum_nonpos hn)
  obtain ⟨i,hi,hp⟩ := he
  obtain ⟨t,d,ht,he,hq⟩ := h.layer _ (mem_range.mp hi) hp
  have hs : d 0 = spaceMass n lim := hq.volume
  rw [← hs]
  exact ⟨Nat.cast_pos.mpr (hq.stage.positive 0 (Nat.zero_le _)),hq.size,hq.stage.dim_deg.2⟩
theorem Focus.total (h : Focus N π e lim Λ n rows) (hm : 0 < μ)
    (hn : ∀ i ∈ U, ∀ j ∈ U, L i ≤ L j → i = j)
    (hh : ∀ i ∈ U, Site N π (paddedBox e F lim) Λ (spaceMass n lim) n (L i) (z i) (q i) (k i) (low i))
    (hd : ∀ i ∈ U, ∀ j < n, k i ≤ j → z i ≤ low i (j+1))
    (hy : ∀ i ∈ U, low i n ≤ μ)
    (ha : ∀ i ∈ U, z i ≤ a) :
    ∑ i ∈ U, rise a (z i) (low i) (q i) (k i) n ≤ 1 := by
  obtain ⟨hW,hcard,hdeg⟩ := h.full hm
  have ht := h.clock.inside (g:=1) hW (padded_good ..) (show (⊥ : Ideal B).IsPrime from inferInstance)
    (by rw [dim_zero_ideal,hcard]) (le_refl n) hcard hn hh
    (by
      intro i hi
      obtain ⟨m,⟨Q⟩,hb⟩ := (hh i hi).probe
      exact ⟨m,Q,hb,Q.initial.ge⟩)
    hd (fun i hi => (hy i hi).trans h.bottom) ha
  rw [tsub_self,pow_zero,div_one,mul_one,hdeg] at ht
  exact le_of_mul_le_mul_right (ht.trans_eq (one_mul _).symm) hW
end Atlas71.Multi
end
end

/- AtlasCeiling71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
def minCut : ℚ := start + val 5698460
def minTime : ℚ := val 12238600
theorem minCut_le : minCut ≤ minTime := by
  norm_num [minCut,minTime,start,Dual.val,Dual.unit,Certificate.rat]
theorem stop_lt : stopAt < minCut := by
  norm_num [minCut,stopAt,start,Dual.val,Dual.unit,Certificate.rat]
theorem minTime_pos : 0 < minTime := Dual.val_pos (by decide)
theorem middle_lt : middle < stopAt := by
  norm_num [middle,stopAt,Dual.val,Dual.unit,Certificate.rat]
theorem start_lt : start < middle := by
  norm_num [middle,start,Dual.val,Dual.unit,Certificate.rat]
theorem Early.minCut (ht : Early N C P start (val p.gap) τ) (sd : Schedule p c E) :
    Early N C P start (val 5698460) τ :=
  ⟨ht.1,fun J hj hl hd => (add_le_add_right sd.first _).trans (ht.2 J hj hl hd)⟩
local instance : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
theorem Survey.parents (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (l : Pane) (hf : Focus N l.π fourSlots (rest l.o limits) (unitC C) 4 tab)
    (hn : Set.InjOn M U₀) (hp : ∀ i ∈ U₀, Parent (M i) (ax i))
    (ht : ∀ i ∈ U₀, Early N C (M i) start (val p.gap) τ) (hm : τ ≤ stopAt) :
    (∑ i ∈ U₀, l.actual E (ax i) (M i))*((minTime-τ)*(minCut-τ)) ≤ E*Dual.V := by
  have hs : τ ≤ minCut := hm.trans stop_lt.le
  have ha := hs.trans minCut_le
  have he := hf.total (L:=fun i => l.image (M i)) (z:=fun _ => τ) (k:=fun _ => 2)
    (q:=fun i => l.actual E (ax i) (M i)/(E*Dual.V)) (a:=minTime)
    (low:=fun _ => parentFloor minTime start (val 5698460))
    (minTime_pos.trans_le sd.minimum)
    (U:=U₀)
    (by
      intro i hi j hj h
      have h₁ := hp i hi
      have h₂ := hp j hj
      have h₃ := l.compare h₁.prime (l.ind h₁.prime h₁.seeds) h₂.prime (l.ind h₂.prime h₂.seeds) h
      exact hn hi hj (prime_eq_of_dim h₁.prime h₂.prime.ne_top h₃ (by rw [h₁.size,h₂.size])))
    (fun i hi => l.site_parent ss.weights ss.scale (hp i hi) ((ht i hi).minCut sd) _)
    (fun _ _ j hj hk => by interval_cases j;exact hs;exact ha)
    (fun _ _ => sd.minimum) (fun _ _ => ha)
  simp only [parent_rise,show min minTime (start+val 5698460) = minCut from min_eq_right minCut_le,
    ← sum_mul,← sum_div,div_mul_eq_mul_div] at he
  exact (div_le_one (mul_pos ss.scale.large Dual.V_pos)).mp he
theorem Survey.ceiling (ss : Survey N G C E p tab) (sd : Schedule p c E)
    (l : Pane) (hf : Focus N l.π fourSlots (rest l.o limits) (unitC C) 4 tab)
    (hp : Parent P axis) (ht : Early N C P start (val p.gap) τ) (hm : τ ≤ stopAt) :
    l.actual E axis P ≤ 6150 := by
  have hh := ss.parents sd l hf (U₀:=univ (α:=Unit)) (M:=fun _ => P) (ax:=fun _ => axis)
    (fun _ _ _ _ _ => Subsingleton.elim ..) (fun _ _ => hp)
    (fun _ _ => ⟨ht.1.trans hm,ht.2⟩) (le_refl stopAt)
  have he := sd.high
  norm_num [minTime,minCut,stopAt,start,Dual.val,Dual.unit,Certificate.rat,Dual.V,Dual.E₁] at hh he
  linarith only [hh,he]
end Iris71.Geo
end
end

/- AtlasBoardSource71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
theorem invoice_equal {Q Q' : Motion} (h : Lens.Invoices Q U₀ M count)
    (hL : Q'.L = Q.L) (hA : Q'.A = Q.A) : Lens.Invoices Q' U₀ M count := by
  intro F hf hx hb
  rw [hL,hA]
  exact h _ hf hx hb
theorem Stated.priceG {f : ℚ} (h : Stated N C E s P axis ρ)
    (hf : 2*f ≤ smallFront) (he : ρ.family ≠ .base) : f*ρ.G ≤ ρ.N := by
  have hv := mul_le_mul_of_nonneg_right hf h.basic.degree
  have ha := mul_le_mul_of_nonneg_left h.front (show 0 ≤ smallFront from Dual.val_nn _)
  linarith only [hv,ha,(h.required he).1]
theorem Stated.priceH {f : ℚ} (h : Stated N C E s P axis ρ)
    (hf : f ≤ smallBack) (he : ρ.family ≠ .base) : f*ρ.H ≤ ρ.N :=
  (mul_le_mul_of_nonneg_right (hf.trans (by norm_num [smallBack,smallFront,Dual.val,
    Dual.unit,Certificate.rat])) h.basic.height).trans (h.required he).1
theorem Stated.priceJ {f : ℚ} (h : Stated N C E s P axis ρ)
    (hf : f ≤ smallBack) (he : ρ.family ≠ .base) : f*ρ.J ≤ ρ.N :=
  (mul_le_mul_of_nonneg_right hf h.basic.reverse).trans (h.required he).2
theorem Board.moment {τ ι ν : Type} [Fintype τ] [Fintype ι] [Fintype ν]
    (h : Board N C E (val p.gap) U₀ M ax u) (ss : Survey N G C E p tab) (l₀ : Lens τ ι ν)
    {Q : Motion} (hc : l₀.Compatible Q E)
    (hF : Focus N l₀.π l₀.u l₀.lim (unitC C) (l₀.n+2) tab)
    (hz : Lens.Invoices Q U₀ M (fun i => (u i).N))
    (filter : Family → Bool) (f : Entry → ℚ) (hb : filter .base = false)
    (hn : ∀ i ∈ U₀, 0 ≤ f (u i))
    (ha : ∀ i ∈ U₀, M i ≠ ⊥ → f (u i) = l₀.bill E (ax i) (M i))
    (hp : ∀ i ∈ U₀, (u i).family ≠ .base → Q.f * f (u i) ≤ (u i).N)
    (hg : ∀ i ∈ U₀, filter (u i).family → l₀.Screen Q (M i)) :
    Q.Source ℕ tab U₀ (fun i => if filter (u i).family then f (u i) else 0)
      (fun i => (u i).t) (fun i => (u i).N) := by
  have hne (i : κ) (hi : i ∈ U₀) (he : filter (u i).family) : M i ≠ ⊥ := by
    intro h₀
    rw [((h.has i hi).zero h₀).1,hb] at he
    contradiction
  apply l₀.source (M:=M) (ax:=ax) ss.weights ss.scale hc hF ss.box _ _ _ _ _ hz
  · intro i hi; split;exact hn i hi;exact le_rfl
  · exact fun i hi => (Dual.val_nn _).trans (h.has i hi).basic.time
  · intro i hi
    split
    next he => exact hp i hi (by intro he';rw [he',hb] at he;contradiction)
    rw [mul_zero]
    exact (h.has i hi).basic.samples
  · intro i hi hn' j hj hm
    split at hn' <;> [skip;contradiction]
    split at hm <;> [skip;contradiction]
    exact h.inj (mem_filter.mpr ⟨hi,hne i hi (by assumption)⟩)
      (mem_filter.mpr ⟨hj,hne j hj (by assumption)⟩)
  intro i hi hn'
  split at hn' <;> [skip;contradiction]
  have he : filter (u i).family := by assumption
  have hm := hne i hi he
  rw [ite_eq_left he]
  exact ⟨(h.has i hi).parent hm,ha i hi hm,hg i hi he,((h.has i hi).early hm).1⟩
end Iris71.Geo
end
end

/- AtlasBoard71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
theorem Board.sources (h : Board N C E (val p.gap) U₀ M ax u)
    (ss : Survey N G C E p tab)
    (hs : Lens.Invoices p.G U₀ M (fun i => (u i).N))
    (hL : ∀ i ∈ U₀, Dual.Local c D₁ (u i))
    (htot : (∑ i ∈ U₀, (u i).Q) ≤ x)
    (hr : Pressure tab (val 250000) (val p.gap) (val 205000) x) :
    Dual.Sources ℕ p c D₁ U₀ u tab x := by
  have r := ss.recipe
  have hH := invoice_equal (Q':=p.H) hs (r.L.2.1.trans r.L.1.symm) r.A.1
  have hg := invoice_equal (Q':=p.g) hs (r.L.2.2.1.trans r.L.1.symm) r.A.2.1
  have hh := invoice_equal (Q':=p.h) hs (r.L.2.2.2.trans r.L.1.symm) r.A.2.2
  refine ⟨fun i hi => (h.has i hi).basic,hL,htot,hr,?_,?_,?_,?_,?_,?_,?_⟩
  · exact h.moment ss baseLens r.G ss.base hs Family.strongG Entry.G rfl
      (fun i hi => (h.has i hi).basic.degree) (fun i hi => (h.has i hi).degree)
      (fun i hi => (h.has i hi).priceG r.fg) (fun i hi => (h.has i hi).kind.sG r)
  · exact h.moment ss firstPane.lens (r.H firstPane) ss.left hH Family.strongH Entry.H rfl
      (fun i hi => (h.has i hi).basic.height) (fun i hi => (h.has i hi).height)
      (fun i hi => (h.has i hi).priceH r.fh) (fun i hi => (h.has i hi).kind.sH r)
  · exact h.moment ss secondPane.lens (r.H secondPane) ss.right hH Family.strongJ Entry.J rfl
      (fun i hi => (h.has i hi).basic.reverse) (fun i hi => (h.has i hi).reverse)
      (fun i hi => (h.has i hi).priceJ r.fh) (fun i hi => (h.has i hi).kind.sJ r)
  · exact h.moment ss baseLens r.g ss.base hg Family.useG Entry.G rfl
      (fun i hi => (h.has i hi).basic.degree) (fun i hi => (h.has i hi).degree)
      (fun i hi => (h.has i hi).priceG r.fg') (fun i hi => (h.has i hi).kind.g r)
  · exact h.moment ss firstPane.lens r.h ss.left hh Family.useH Entry.H rfl
      (fun i hi => (h.has i hi).basic.height) (fun i hi => (h.has i hi).height)
      (fun i hi => (h.has i hi).priceH r.fh') (fun i hi => (h.has i hi).kind.h r)
  · exact h.coarse ss firstPane ss.left (fun i hi => (h.has i hi).basic.height)
      (fun i hi => (h.has i hi).height) (fun i hi he => ((h.has i hi).zero he).2.2.1)
  exact h.coarse ss secondPane ss.right (fun i hi => (h.has i hi).basic.reverse)
    (fun i hi => (h.has i hi).reverse) (fun i hi he => ((h.has i hi).zero he).2.2.2)
end Iris71.Geo
end
end

/- AtlasDesk71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Certificate (Bin Table PayTable Prefix)
variable {b₀ : Bin}
def Designed (p : Parameters) := ∃ b₀ : Bin,
  Bin.Valid.{0,0,0,0,0,0,0,0,0} b₀ p ∧ b₀.table.H (b₀.table.size-1) ≤ 525*100000000 ∧ b₀.table.B (b₀.table.size-1) ≤ 1496*100000000 ∧ ∀ L : Layers (val p.mass), PayTable L 1024 100000000 b₀.X
theorem designed880 : Designed params880 := ⟨bin880 0,validBin880_0,by decide +kernel,by decide +kernel,fun _ => X880_0pay⟩
theorem designedBase : Designed paramsBase := ⟨binBase 0,validBinBase_0,by decide +kernel,by decide +kernel,fun _ => XBase_0pay⟩
theorem designed1080 : Designed params1080 := ⟨bin1080 0,validBin1080_0,by decide +kernel,by decide +kernel,fun _ => X1080_0pay⟩
theorem end_sum {T : Certificate.Table} {f : ℕ → ℕ} (hT : T.Valid)
    (hw : Prefix U₀ w t 100000000 T.size T.right f)
    (ht : ∀ i ∈ U₀, t i ≤ stopAt) (hf : ∀ i < T.size, f i ≤ n*100000000) :
    (∑ i ∈ U₀, w i) ≤ (n:ℚ) := by
  have hn := Nat.sub_lt hT.pos (show 0 < 1 by decide)
  have hh := hw _ hn
  change (∑ j ∈ U₀ with t j ≤ val (T.right (T.size-1)), w j) ≤ val (f (T.size-1)) at hh
  rw [filter_true_of_mem (fun i hi => (ht i hi).trans (Dual.val_le.mpr hT.last))] at hh
  exact hh.trans ((Dual.val_le.mpr (hf _ hn)).trans_eq (Dual.val_whole n))
theorem Designed.coarse (h : Designed p) (hm : Mass U₀ w t start stopAt)
    (hh : CoarseSource tab start (val p.gap) (p.G.E*p.G.V) U₀ w t) :
    (∑ i ∈ U₀, w i) ≤ 1496 := by
  obtain ⟨b,hv,_,hb,hx⟩ := h
  have q := hv.coarse (hx tab) hh hm
  have hn := Nat.sub_lt hv.grid.pos (show 0 < 1 by decide)
  have hs := q.pref _ hn
  change (∑ j ∈ U₀ with t j ≤ val (b.table.right (b.table.size-1)), w j) ≤
    val (b.table.B (b.table.size-1)) at hs
  rw [filter_true_of_mem (fun i hi => (hm.hi i hi).trans (Dual.val_le.mpr hv.grid.last))] at hs
  exact_mod_cast hs.trans ((Dual.val_le.mpr hb).trans_eq (Dual.val_whole 1496))
theorem Designed.strongG (h : Designed p) (hh : p.G.Source ℕ tab U₀ w t count)
    (ht : ∀ i ∈ U₀, t i ≤ stopAt) :
    (∑ i ∈ U₀, w i) ≤ 413 := by
  obtain ⟨b,hv,_,_,hx⟩ := h
  have q := hv.strongG (hx tab) hh
  exact_mod_cast end_sum (n:=413) hv.grid q ht (fun i hi => (hv.grid.row i hi).2.2.2.2.1)
theorem Designed.strongH (h : Designed p) (hh : p.H.Source ℕ tab U₀ w t count)
    (ht : ∀ i ∈ U₀, t i ≤ stopAt) :
    (∑ i ∈ U₀, w i) ≤ 525 := by
  obtain ⟨b,hv,hc,_,hx⟩ := h
  have q := hv.strongH (hx tab) hh
  have hn := Nat.sub_lt hv.grid.pos (show 0 < 1 by decide)
  have hm := q _ hn
  change (∑ j ∈ U₀ with t j ≤ val (b.table.right (b.table.size-1)), w j) ≤
    val (b.table.H (b.table.size-1)) at hm
  rw [filter_true_of_mem (fun i hi => (ht i hi).trans (Dual.val_le.mpr hv.grid.last))] at hm
  exact_mod_cast hm.trans ((Dual.val_le.mpr hc).trans_eq (Dual.val_whole 525))
theorem Designed.weakG (h : Designed p) (hh : p.g.Source ℕ tab U₀ w t count)
    (ht : ∀ i ∈ U₀, t i ≤ stopAt) (hl : ∀ i ∈ U₀, start ≤ t i) :
    (∑ i ∈ U₀, w i) ≤ 831 := by
  obtain ⟨b,hv,_,_,hx⟩ := h
  have q := hv.weakG (hx tab) hh ⟨hh.nonneg,hl,ht⟩
  exact_mod_cast end_sum (n:=831) hv.grid q.pref ht (fun i hi => (hv.grid.row i hi).2.2.2.2.2.2.1)
theorem Survey.aggregate (ss : Survey N G C E p tab) (hd : Designed p)
    (l : Pane) (hf : Focus N l.π fourSlots (rest l.o limits) (unitC C) 4 tab)
    (hn : Set.InjOn M U₀) (hp : ∀ i ∈ U₀, Parent (M i) (ax i))
    (ht : ∀ i ∈ U₀, Early N C (M i) start (val p.gap) (t i))
    (hz : ∀ i ∈ U₀, start ≤ t i) (hm : ∀ i ∈ U₀, t i ≤ stopAt) :
    (∑ i ∈ U₀, l.actual E (ax i) (M i)) ≤ 1496 := by
  apply hd.coarse (tab:=tab) ⟨fun i hi => l.actual_nn ss.scale.large (hp i hi),hz,hm⟩
  rw [ss.recipe.G.heavy,ss.recipe.G.volume]
  exact l.coarse ss.weights ss.scale (Dual.val_nn _) ss.recipe.gap hf hn hp ht hz
theorem Survey.peak (ss : Survey N G C E p tab) (hd : Designed p)
    (l : Pane) (hf : Focus N l.π fourSlots (rest l.o limits) (unitC C) 4 tab)
    (hp : Parent P axis) (ht : Early N C P start (val p.gap) τ) (hz : start ≤ τ)
    (hm : τ ≤ stopAt) : l.actual E axis P ≤ 1500 := by
  apply le_trans (b:=(1496:ℚ)) _ (by norm_num)
  simpa using ss.aggregate hd l hf (U₀:=univ (α:=Unit)) (M:=fun _ => P) (ax:=fun _ => axis)
    (t:=fun _ => τ) (fun _ _ _ _ _ => Subsingleton.elim ..) (fun _ _ => hp)
    (fun _ _ => ht) (fun _ _ => hz) (fun _ _ => hm)
end Iris71.Geo
end
end
end
end

section
-- Adapted from the Koala 71.00 proof, with the residual coefficients retained.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false

section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
theorem Board.fixed_moment {τ ι ν : Type} [Fintype τ] [Fintype ι] [Fintype ν]
    (h : Board N C E (val p.gap) U₀ M ax u) (ss : Survey N G C E p tab) (l₀ : Lens τ ι ν)
    {Q : Motion} (hc : l₀.Compatible Q E)
    (hz : Lens.Invoices Q U₀ M (fun i => (u i).N))
    (filter : Family → Bool) (f : Entry → ℚ) (hb : filter .base = false)
    (hn : ∀ i ∈ U₀, 0 ≤ f (u i))
    (ha : ∀ i ∈ U₀, M i ≠ ⊥ → f (u i) = l₀.bill E (ax i) (M i))
    (hp : ∀ i ∈ U₀, (u i).family ≠ .base → Q.f * f (u i) ≤ (u i).N)
    (hg : ∀ i ∈ U₀, filter (u i).family → l₀.Screen Q (M i)) :
    l₀.FixedSource N C Q tab U₀ (fun i => if filter (u i).family then f (u i) else 0)
      (fun i => (u i).t) (fun i => (u i).N) := by
  have hne (i : κ) (hi : i ∈ U₀) (he : filter (u i).family) : M i ≠ ⊥ := by
    intro h₀
    rw [((h.has i hi).zero h₀).1,hb] at he
    contradiction
  apply l₀.source_fixed (M:=M) (ax:=ax) ss.weights ss.scale hc ss.box _ _ _ _ _ hz
  · intro i hi; split;exact hn i hi;exact le_rfl
  · exact fun i hi => (Dual.val_nn _).trans (h.has i hi).basic.time
  · intro i hi
    split
    next he => exact hp i hi (by intro he';rw [he',hb] at he;contradiction)
    rw [mul_zero]
    exact (h.has i hi).basic.samples
  · intro i hi hn' j hj hm
    split at hn' <;> [skip;contradiction]
    split at hm <;> [skip;contradiction]
    exact h.inj (mem_filter.mpr ⟨hi,hne i hi (by assumption)⟩)
      (mem_filter.mpr ⟨hj,hne j hj (by assumption)⟩)
  intro i hi hn'
  split at hn' <;> [skip;contradiction]
  have he : filter (u i).family := by assumption
  have hm := hne i hi he
  rw [ite_eq_left he]
  exact ⟨(h.has i hi).parent hm,ha i hi hm,hg i hi he,((h.has i hi).early hm).1⟩
end Iris71.Geo
end
end

section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}

variable {Q : Motion} {t₀ b₀ : ℚ}

theorem Survey.linkG (ss : Survey N G C E p tab)
    (hSh : Shadow N C (Certificate.shadowEdge (val p.gap)) (Certificate.shadowRate (val p.gap)))
    (hp : firstPane.FixedPressure N C tab t₀ (val p.gap) b₀ x)
    (h : baseLens.FixedSource N C Q tab U₀ w t count) :
    Q.Linked ℕ 3 tab U₀ w t count t₀ (val p.gap) b₀ x := by
  refine ⟨h.nonneg,h.time,h.price,?_⟩
  intro I hI hpos i hi hR
  obtain ⟨j,d,f,hj,he,q,u,hc⟩ := ss.synchronized hi hR
  exact ⟨u.four,q.three,hp i hi hR j f hj he u,
    by have hu := hSh hj u; rwa [he] at hu,.base q.three hc,
    h.layer I hI hpos i hi hR j d hj he q⟩

theorem Survey.linkH (ss : Survey N G C E p tab)
    (hSh : Shadow N C (Certificate.shadowEdge (val p.gap)) (Certificate.shadowRate (val p.gap)))
    (hp : firstPane.FixedPressure N C tab t₀ (val p.gap) b₀ x)
    (h : firstPane.lens.FixedSource N C Q tab U₀ w t count) :
    Q.Linked ℕ 4 tab U₀ w t count t₀ (val p.gap) b₀ x := by
  refine ⟨h.nonneg,h.time,h.price,?_⟩
  intro I hI hpos i hi hR
  obtain ⟨j,d,hj,he,u⟩ := ss.left.layer i hi hR
  exact ⟨u.four,u.four.toResidual3,hp i hi hR j d hj he u,
    by have hu := hSh hj u; rwa [he] at hu,.left,
    h.layer I hI hpos i hi hR j d hj he u⟩

theorem Survey.linkJ (ss : Survey N G C E p tab)
    (hSh : Shadow N C (Certificate.shadowEdge (val p.gap)) (Certificate.shadowRate (val p.gap)))
    (hp : firstPane.FixedPressure N C tab t₀ (val p.gap) b₀ x)
    (h : secondPane.lens.FixedSource N C Q tab U₀ w t count) :
    Q.Linked ℕ 5 tab U₀ w t count t₀ (val p.gap) b₀ x := by
  refine ⟨h.nonneg,h.time,h.price,?_⟩
  intro I hI hpos i hi hR
  obtain ⟨j,d,f,hj,he,q,u,hc⟩ := ss.reverseSynchronized hi hR
  exact ⟨u.four,q.four.toResidual3,hp i hi hR j f hj he u,
    by have hu := hSh hj u; rwa [he] at hu,.right q.four hc,
    h.layer I hI hpos i hi hR j d hj he q⟩

theorem Board.linked_sources (h : Board N C E (val p.gap) U₀ M ax u)
    (ss : Survey N G C E p tab)
    (hs : Lens.Invoices p.G U₀ M (fun i => (u i).N))
    (hL : ∀ i ∈ U₀, Dual.Local c D₁ (u i))
    (htot : (∑ i ∈ U₀, (u i).Q) ≤ x)
    (hSh : Shadow N C (Certificate.shadowEdge (val p.gap)) (Certificate.shadowRate (val p.gap)))
    (hr : firstPane.FixedPressure N C tab (val 250000) (val p.gap) (val 205000) x) :
    Dual.LinkedSources ℕ p c D₁ U₀ u tab x := by
  have r := ss.recipe
  have hH := invoice_equal (Q':=p.H) hs (r.L.2.1.trans r.L.1.symm) r.A.1
  have hg := invoice_equal (Q':=p.g) hs (r.L.2.2.1.trans r.L.1.symm) r.A.2.1
  have hh := invoice_equal (Q':=p.h) hs (r.L.2.2.2.trans r.L.1.symm) r.A.2.2
  refine ⟨h.sources ss hs hL htot (hr.pressure ss.left),?_,?_,?_,?_,?_⟩
  · apply ss.linkG hSh hr
    exact h.fixed_moment ss baseLens r.G hs Family.strongG Entry.G rfl
      (fun i hi => (h.has i hi).basic.degree) (fun i hi => (h.has i hi).degree)
      (fun i hi => (h.has i hi).priceG r.fg) (fun i hi => (h.has i hi).kind.sG r)
  · apply ss.linkH hSh hr
    exact h.fixed_moment ss firstPane.lens (r.H firstPane) hH Family.strongH Entry.H rfl
      (fun i hi => (h.has i hi).basic.height) (fun i hi => (h.has i hi).height)
      (fun i hi => (h.has i hi).priceH r.fh) (fun i hi => (h.has i hi).kind.sH r)
  · apply ss.linkJ hSh hr
    exact h.fixed_moment ss secondPane.lens (r.H secondPane) hH Family.strongJ Entry.J rfl
      (fun i hi => (h.has i hi).basic.reverse) (fun i hi => (h.has i hi).reverse)
      (fun i hi => (h.has i hi).priceJ r.fh) (fun i hi => (h.has i hi).kind.sJ r)
  · apply ss.linkG hSh hr
    exact h.fixed_moment ss baseLens r.g hg Family.useG Entry.G rfl
      (fun i hi => (h.has i hi).basic.degree) (fun i hi => (h.has i hi).degree)
      (fun i hi => (h.has i hi).priceG r.fg') (fun i hi => (h.has i hi).kind.g r)
  · apply ss.linkH hSh hr
    exact h.fixed_moment ss firstPane.lens r.h hh Family.useH Entry.H rfl
      (fun i hi => (h.has i hi).basic.height) (fun i hi => (h.has i hi).height)
      (fun i hi => (h.has i hi).priceH r.fh') (fun i hi => (h.has i hi).kind.h r)
end Iris71.Geo
end
end
end
