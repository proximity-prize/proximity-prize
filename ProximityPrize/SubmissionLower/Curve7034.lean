import ProximityPrize.SubmissionLower.Graph7034
import ProximityPrize.SubmissionLower.WeightedBezout7024
import ProximityPrize.SubmissionLower.IsolatedJet22J7014

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

namespace Koala7034

noncomputable section
open MvPolynomial Finset
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000 jetPoint)
open K1 (K I)
open K1_14 (L liftPoly)
open scoped Classical BigOperators

open Koala7000.Bezout3Cap (pointKer4 DimLE4 dimLE4_after_section one_le_lengthAt4)
open Koala7014.Bezout4Cap
open Koala7014.CascadePair (sum_surfs_mixedDeg4_le_I4 minimalPrime_pair_dim2 minimalPrime_surfCut_dim1)
open Koala7000.StaticDiff (label_injective one_le_curveDeg4_J0_of_vertical one_le_curveDeg4_U_of_domZ)
open Koala7014.IsolatedJet22J (selectedJet selected_jet_7034 Kcost1 lamMode1)
open Koala7000.FloorBeforeFrob (isolatedCurve22J_of_minimalPrime)

/-- Retraction onto equations involving only Y, Z and the label. -/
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

private lemma surface_cut_degrees {f g : Poly4} (hf : Irreducible f)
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

/-! Two different values of one coordinate exclude every polynomial relation
in that coordinate over the coefficient field. -/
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


/-- The four-dimensional comparison only needs a 2D degree box on the
plane E = 0. This window keeps the multiplier equal to 89/10. -/
def planeCap (d r : ℕ) : Cap4 := (d,r,0,r)

lemma plane_ch {d r : ℕ} (h : r ≤ d) : Chamber4 (planeCap d r) := by
  simp [planeCap,Chamber4,h]

lemma plane_cost {d r k : ℕ} (hr : r ≤ d) (hd : d ≤ 280) (hr' : r ≤ 66) (hk : k ≤ 135235) :
    1000 * lamMode1 178953 k (planeCap d r) < 129 * p7000 ∧
    Kcost1 178953 k (planeCap d r) ≤ 89000 := by
  have h0 : lamMode1 178953 135235 (planeCap d r) ≤ 17380000 := by
    change 39473 * (d-r) + 135235 * r ≤ _
    omega
  have h1 : lamMode1 178953 k (planeCap d r) ≤ 17380000 :=
    (Koala7014.CascadePair.lamMode1_mono_k hk).trans h0
  constructor
  · change _ < 274861129857
    omega
  unfold Kcost1
  dsimp only
  apply max_le le_rfl
  set lam := lamMode1 178953 k (planeCap d r)
  set a := p7000 - 4 * lam
  have ha : 2061186433 ≤ a := by
    change 2061186433 ≤ 2130706433 - 4 * lam
    omega
  have ha0 : 0 < a := by omega
  have hup : p7000 + 4 * lam ≤ 2200226433 := by
    change 2130706433 + 4 * lam ≤ _
    omega
  rw [Nat.div_le_iff_le_mul_add_pred (Nat.mul_pos ha0 ha0)]
  have h2 : 80000 * p7000 * (p7000 + 4 * lam) ≤ 89000 * (a * a) := by
    have hmul : 80000 * p7000 * (p7000 + 4 * lam) ≤ 80000 * 2130706433 * 2200226433 :=
      Nat.mul_le_mul_left _ hup
    have hsq : 2061186433 * 2061186433 ≤ a * a := Nat.mul_le_mul ha ha
    have hlo : 89000 * (2061186433 * 2061186433) ≤ 89000 * (a * a) := Nat.mul_le_mul_left _ hsq
    have hnum : 80000 * 2130706433 * 2200226433 ≤ 89000 * (2061186433 * 2061186433) := by decide
    exact hmul.trans (hnum.trans hlo)
  omega

lemma selZ_inj {h A : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A M Γ) : Function.Injective fun γ => selectedJet false M F γ 3 := by
  intro a b he
  apply label_injective M
  apply (algebraMap K L).injective
  apply Polynomial.C_injective
  exact IsFractionRing.injective (Polynomial L) BaseField he

lemma selY_inj {h A : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A M Γ) : Set.InjOn (fun γ => selectedJet false M F γ 0) (Γ : Set K) := by
  intro a ha b hb he
  apply F.distinct ha hb
  have hL : liftPoly (F.scalar a) = liftPoly (F.scalar b) :=
    IsFractionRing.injective (Polynomial L) BaseField he
  exact Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL

def charge (x y : Class4) (l : Cap4) : ℤ :=
  10 * I4 x y J0Class4 J0Class4 + 10 * I4 x y J0Class4 UClass4 +
  89 * I4 x y J0Class4 (l,0)

theorem curve_count {u del} (M : P1.ModelAt 35309 u del) {Γ : Finset K}
    (F : P1.FamilyAt 178953 M Γ) (hlo : 391 ≤ M.overhead) (hhi : M.overhead ≤ 4164)
    {f g : Poly4} (hf : Irreducible f) (hp : onPlane f = f) (hg : onPlane g = g) (hnd : ¬f ∣ g)
    {x y : Class4} (hx : Chamber4 x.1) (hy : Chamber4 y.1)
    (hfx : HasCap4 f x) (hgy : HasCap4 g y)
    {d r : ℕ} (hr : r ≤ d) (hd : d ≤ 280) (hr' : r ≤ 66) (hpos : 1 ≤ d)
    (h1 : x.1.1 + y.1.1 ≤ d + 2)
    (h2 : x.1.2.1 + y.1.2.1 ≤ r + 1)
    (h3 : x.1.2.2.1 + y.1.2.2.1 = 0)
    (h4 : x.1.2.2.2 + y.1.2.2.2 ≤ r + 1)
    (hU : I4 x y J0Class4 UClass4 < (p7000 : ℤ))
    {Δ : Finset K} (hs : Δ ⊆ Γ)
    (hvf : ∀ γ ∈ Δ, eval (selectedJet false M F γ) f = 0)
    (hvg : ∀ γ ∈ Δ, eval (selectedJet false M F γ) g = 0) :
    10 * (Δ.card : ℤ) ≤ charge x y (planeCap d r) := by
  let l := planeCap d r
  have hch : Chamber4 l := plane_ch hr
  have hP := surface_prime hf hp
  have hir : Irreducible (MvPolynomial.X 2 : Poly4) := prime_X.irreducible
  have hgP : g ∉ surface f := by rw [surface_mem hp,hg];exact hnd
  obtain ⟨hdim,hndim⟩ := minimalPrime_pair_dim2 hir (surface_proper hf.ne_zero hp) (surface_min hf hp)
  let J := surface f ⊔ Ideal.span {g}
  let Q (γ : K) := selectedJet false M F γ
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
        rfl
      · exact RingHom.mem_ker.mpr (hvf γ hγ)
    have : (pointKer4 (Q γ)).IsPrime := RingHom.ker_isPrime _
    obtain ⟨C, hm, hle⟩ := Ideal.exists_minimalPrimes_le he
    have hγC : γ ∈ pts C := Finset.mem_filter.mpr ⟨hγ,hle⟩
    exact Finset.mem_biUnion.mpr ⟨C,Finset.mem_filter.mpr ⟨Ideal.mem_minimalPrimesFinset.mpr hm,γ,hγC⟩,hγC⟩
  have hdv := surface_cut_degrees hf hp hgP hx hy hfx hgy T hmin
  let k := 131071 + M.overhead.toNat
  obtain ⟨heps,hk⟩ := plane_cost hr hd hr' (show k ≤ 135235 by unfold k;omega)
  have hone : ∀ C ∈ T,
      10 * ((pts C).card : ℚ) ≤ 10 * curveDeg4 C J0Class4 + 10 * curveDeg4 C UClass4 +
        89 * curveDeg4 C (l,0) := by
    intro C hC
    have hc := hmin C hC
    obtain ⟨hc1,hc0⟩ := minimalPrime_surfCut_dim1 hP hdim hndim hgP hc
    have hnonneg (v : Class4) : 0 ≤ curveDeg4 C v :=
      mixedDeg4_nonneg _ C {0} (by simpa using hc1)
    have hJ := hnonneg J0Class4
    have hV := hnonneg UClass4
    have hL := hnonneg (l,0)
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
      (show Q a 3 ≠ Q b 3 from fun h => hab (selZ_inj M F h))
    have hy0 := coordinate_free hc.isPrime hxa hxb
      (show Q a 0 ≠ Q b 0 from fun h => hab (selY_inj M F (hsub ha) (hsub hb) h))
    have hdeg : curveDeg4 C UClass4 < (p7000 : ℚ) := by
      have h := surface_cut_degrees hf hp hgP hx hy hfx hgy {C}
        (fun t ht => (Finset.mem_singleton.mp ht).symm ▸ hc) UClass4 chamber4_U
      rw [Finset.sum_singleton] at h
      exact h.trans_lt (by exact_mod_cast hU)
    have he : J = Ideal.span {MvPolynomial.X 2, f, g} := by
      unfold J surface;rw [Ideal.span_insert,Ideal.span_insert,Ideal.span_insert]
      ac_rfl
    rw [he] at hc
    have hi := isolatedCurve22J_of_minimalPrime hch hpos heps hc.isPrime hc1 hz hy0 hdeg
      chamber4_J0 hx hy
      (by change 1 + _ + _ ≤ d + 3;omega)
      (by change 1 + _ + _ ≤ r + 2;omega)
      (by change 1 + _ + _ ≤ 0 + 1;omega)
      (by change 2 + _ + _ ≤ r + 3;omega)
      hasCap4_X_2 hfx hgy hc
    have hi' := selected_jet_7034 false M F (by omega) hhi l C (Or.inr rfl) hi
      (pts C) hsub (fun γ hγ f hf => by
        have h0 : C ≤ pointKer4 (Q γ) := (Finset.mem_filter.mp hγ).2
        exact RingHom.mem_ker.mp (h0 hf))
    rw [deg4Cap_eq_curveDeg4 hc1 hch] at hi'
    push_cast at hi'
    have hkk : (Kcost1 178953 k l : ℚ) ≤ 89000 := by exact_mod_cast hk
    have hll := mul_le_mul_of_nonneg_right hkk hL
    unfold k at hll
    linarith
  have hb : (Δ.card : ℚ) ≤ ∑ C ∈ T, ((pts C).card : ℚ) := by
    exact_mod_cast (Finset.card_le_card hall).trans (Finset.card_biUnion_le)
  have ht := Finset.sum_le_sum hone
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at ht
  have hc : 10 * (Δ.card : ℚ) ≤ (charge x y l : ℚ) := by
    unfold charge
    push_cast
    linarith [hdv J0Class4 chamber4_J0,hdv UClass4 chamber4_U,hdv (l,0) hch]
  exact_mod_cast hc

end
end Koala7034
