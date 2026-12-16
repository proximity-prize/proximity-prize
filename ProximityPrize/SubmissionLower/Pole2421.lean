import ProximityPrize.SubmissionLower.PoleFamily2421
import Mathlib.Algebra.Polynomial.Inductions
import ProximityPrize.SubmissionLower.Ranks85
import ProximityPrize.SubmissionLower.NodeBasis2421
import ProximityPrize.SubmissionLower.Fees2421
import ProximityPrize.SubmissionLower.PoleLocal2421

section Pack
/- Powers of the physical seed, after multiplying by a common denominator,
   and all coefficient polynomials in the translated local parameter. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
namespace Koala6971.TrimBank.Window2421.Transport
noncomputable section
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
  {S : Submodule K R} {z f : R}

def spanAt (S : Submodule K R) (z : R) (n : ℕ) (f : R) :=
  ∀ l : ℕ, l ≤ n → z^l*f ∈ S

theorem affine {n : ℕ} (h : spanAt S z (n+1) f) (a b : K) :
    spanAt S z n (((algebraMap K R a)*z + algebraMap K R b)*f) := by
  intro l hl
  have H := S.add_mem (S.smul_mem a (h (l+1) (by omega))) (S.smul_mem b (h l (by omega)))
  simp only [Algebra.smul_def] at H
  convert H using 1
  ring

theorem product {n : ℕ} (h : spanAt S z n f) {y : R}
    (hy : ∃ a b : K, y = algebraMap K R a*z + algebraMap K R b)
    (m : ℕ) (hm : m ≤ n) :
    spanAt S z (n-m) (y^m*f) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    specialize ih (by omega)
    rw [show n-m = n-(m+1)+1 by omega] at ih
    obtain ⟨a,b,hab⟩ := hy
    have p := affine ih a b
    rw [← hab] at p
    rw [pow_succ', mul_assoc]
    exact p

theorem scaled {n : ℕ} (h : spanAt S z n f) {d x : R}
    (hd : ∃ a b : K, d = algebraMap K R a*z + algebraMap K R b)
    (hx : ∃ a b : K, d*x = algebraMap K R a*z + algebraMap K R b)
    {l : ℕ} (hl : l ≤ n) :
    d^n * x^l * f ∈ S := by
  have h₁ := product h hx l hl
  have h₂ := product h₁ hd (n-l) le_rfl 0 (Nat.zero_le _)
  rw [pow_zero,one_mul,mul_pow,mul_assoc (d^l),← mul_assoc,← pow_add,Nat.sub_add_cancel hl,
    ← mul_assoc] at h₂
  exact h₂

theorem polynomial (t : R) (g : R) (h : ∀ i : ℕ, t^i*g ∈ S)
    (ψ : Polynomial K →+* R) (hψ : ∀ a, ψ (Polynomial.C a) = algebraMap K R a)
    (α : K) (ht : ψ Polynomial.X = t + algebraMap K R α) (P : Polynomial K) :
    ψ P * g ∈ S := by
  suffices ∀ i : ℕ, t^i * (ψ P * g) ∈ S by simpa using this 0
  induction P using Polynomial.induction_on with
  | C a =>
    intro i
    have hn := S.smul_mem a (h i)
    rw [Algebra.smul_def] at hn
    rw [hψ,mul_left_comm]
    exact hn
  | add p q hp hq =>
    intro i
    rw [map_add,add_mul,mul_add]
    exact S.add_mem (hp i) (hq i)
  | monomial n a ih =>
    intro i
    have hn := S.add_mem (ih (i+1)) (S.smul_mem α (ih i))
    rw [Algebra.smul_def] at hn
    rw [pow_succ,← mul_assoc (Polynomial.C a), map_mul, ht]
    convert hn using 1
    ring

theorem generated (t localZ A D E : R) (C a b c l : ℕ)
    (hl : l ≤ C) (h1 : a+b+c ≤ 6789) (h2 : b+2*c ≤ 2258)
    (h3 : a+b+c+2*(b+c) ≤ 10480)
    (d x : R) (hd : ∃ a b : K, d = algebraMap K R a*localZ + algebraMap K R b)
    (hx : ∃ a b : K, d*x = algebraMap K R a*localZ + algebraMap K R b)
    (ψ : Polynomial K →+* R) (hψ : ∀ a, ψ (Polynomial.C a) = algebraMap K R a)
    (α : K) (ht : ψ Polynomial.X = t + algebraMap K R α) (P : Polynomial K) :
    d^C * (ψ P * (x^l * ((localZ+t*A)^a * (A+t*D)^b * (D+t*E)^c))) ∈
      Submodule.span K (localJets C t localZ A D E) := by
  let y := (localZ+t*A)^a * (A+t*D)^b * (D+t*E)^c
  have hs (i : ℕ) : spanAt (Submodule.span K (localJets C t localZ A D E)) localZ C (t^i*y) := by
    intro j hj
    apply Submodule.subset_span
    exact ⟨i,j,a,b,c,hj,h1,h2,h3,by dsimp [y];ring⟩
  have hg (i : ℕ) : t^i * (d^C*x^l*y) ∈ Submodule.span K (localJets C t localZ A D E) := by
    rw [mul_left_comm]
    exact scaled (hs i) hd hx hl
  have hg' := polynomial t _ hg ψ hψ α ht P
  dsimp [y] at hg'
  convert hg' using 1
  ring

end
end Koala6971.TrimBank.Window2421.Transport
end Pack

section Pack
/- Möbius normalization of a seed and the translated coefficient variable. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

namespace Koala6971.TrimBank.Window2421.Transport
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_3
open K1_13_4_2_3_1 (canonical_X canonical_C)
noncomputable section
abbrev e : Polynomial Geom →+* GenericSeed := algebraMap _ _
abbrev u : Geom →+* GenericSeed := algebraMap _ _

theorem e_C (a : Geom) : e (Polynomial.C a) = u a :=
  (IsScalarTower.algebraMap_apply Geom (Polynomial Geom) GenericSeed a).symm

theorem affine_seed {N D : Polynomial Geom} (hd : D ≠ 0)
    (hn : N.natDegree ≤ 1) (hm : D.natDegree ≤ 1)
    (hx : Polynomial.X ∣ N) (hnz : N ≠ 0) (h0 : D.eval 0 ≠ 0) :
    (∃ a b : Geom, (e D)⁻¹ = u a * (e N / e D) + u b) ∧
    (∃ a b : Geom, (e D)⁻¹ * e Polynomial.X = u a * (e N / e D) + u b) := by
  have hN : N = Polynomial.C (N.coeff 1) * Polynomial.X := by
    have eq := Polynomial.eq_X_add_C_of_natDegree_le_one hn
    simpa [(Polynomial.X_dvd_iff.mp hx)] using eq
  have hN1 : N.coeff 1 ≠ 0 := by
    intro ha
    exact hnz (by simpa [ha] using hN)
  have hD0 : D.coeff 0 ≠ 0 := by simpa [Polynomial.coeff_zero_eq_eval_zero] using h0
  have hn' : e N = u (N.coeff 1) * e Polynomial.X := by
    simpa only [map_mul, e_C] using congrArg e hN
  have hd' : e D = u (D.coeff 1)*e Polynomial.X + u (D.coeff 0) := by
    simpa only [map_add,map_mul,e_C] using congrArg e (Polynomial.eq_X_add_C_of_natDegree_le_one hm)
  have hn1' := (map_ne_zero_iff u u.injective).mpr hN1
  have hd0' := (map_ne_zero_iff u u.injective).mpr hD0
  have hde := (map_ne_zero_iff e (IsFractionRing.injective (Polynomial Geom) GenericSeed)).mpr hd
  constructor
  · refine ⟨-(D.coeff 1)/(N.coeff 1 * D.coeff 0),(D.coeff 0)⁻¹,?_⟩
    rw [map_div₀,map_neg,map_mul,map_inv₀,hn']
    field_simp
    rw [hd']
    ring
  · refine ⟨(N.coeff 1)⁻¹,0,?_⟩
    rw [map_zero,add_zero,map_inv₀,hn']
    field_simp

variable {R : Type} [CommRing R] [Algebra Geom R]
def lift (φ : RawRow →ₐ[Geom] R) : GenericSeed →+* R :=
  φ.toRingHom.comp (MvPolynomial.C.comp Polynomial.C)
def coeff (φ : RawRow →ₐ[Geom] R) : Polynomial Geom →+* R :=
  φ.toRingHom.comp (MvPolynomial.C.comp (Polynomial.mapRingHom u))
def tau (φ : RawRow →ₐ[Geom] R) (α : Geom) := φ (MvPolynomial.C (localPole α))
theorem lift_u (φ : RawRow →ₐ[Geom] R) (a : Geom) :
    lift φ (u a) = algebraMap Geom R a := φ.commutes a
theorem coeff_C (φ : RawRow →ₐ[Geom] R) (a : Geom) :
    coeff φ (Polynomial.C a) = algebraMap Geom R a := by
  change φ (MvPolynomial.C ((Polynomial.C a).map u)) = _
  rw [Polynomial.map_C]
  exact lift_u φ a
theorem coeff_X (φ : RawRow →ₐ[Geom] R) (α : Geom) :
    coeff φ Polynomial.X = tau φ α + algebraMap Geom R α := by
  change φ (MvPolynomial.C (Polynomial.X.map u)) = _
  rw [Polynomial.map_X, tau, localPole, map_sub, map_sub, ← lift_u φ α]
  exact (sub_add_cancel _ _).symm

def normalized (φ : RawRow →ₐ[Geom] R) (α : Geom) (z : GenericSeed) :
    PhysicalRow →ₐ[Geom] R where
  toRingHom := (φ.toRingHom.comp (canonical (localPole α))).comp (centered z)
  commutes' a := by
    change φ (canonical _ (centered z (MvPolynomial.C (Polynomial.C a)))) = _
    rw [centered, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, canonical_C]
    exact coeff_C φ a

theorem normalized_monomial (φ : RawRow →ₐ[Geom] R) (α : Geom) (z : GenericSeed)
    (m : SeedVar →₀ ℕ) (P : Polynomial Geom) :
    normalized φ α z (MvPolynomial.monomial m P) =
      coeff φ P * ((lift φ (e Polynomial.X))^(m none) *
        ((lift φ z + tau φ α * φ (MvPolynomial.X 0))^(m (some 0)) *
         (φ (MvPolynomial.X 0) + tau φ α * φ (MvPolynomial.X 1))^(m (some 1)) *
         (φ (MvPolynomial.X 1) + tau φ α * φ (MvPolynomial.X 2))^(m (some 2)))) := by
  classical
  change φ (canonical (localPole α) (centered z (MvPolynomial.monomial m P))) = _
  rw [centered, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fintype.prod_option, Fin.prod_univ_three]
  simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Option.elim, ite_true,
      ite_eq_right (show (1 : Fin 3) ≠ 0 by decide), ite_eq_right (show (2 : Fin 3) ≠ 0 by decide),
      map_mul, map_pow, map_add, canonical_C, canonical_X]
  have j0 (t : Polynomial GenericSeed) : canonicalJet t 0 = MvPolynomial.C t * MvPolynomial.X 0 := rfl
  have j1 (t : Polynomial GenericSeed) : canonicalJet t 1 = MvPolynomial.X 0 + MvPolynomial.C t * MvPolynomial.X 1 := rfl
  have j2 (t : Polynomial GenericSeed) : canonicalJet t 2 = MvPolynomial.X 1 + MvPolynomial.C t * MvPolynomial.X 2 := rfl
  simp only [j0, j1, j2, map_mul, map_add]
  rw [add_comm (φ (MvPolynomial.C (localPole α)) * φ (MvPolynomial.X 0))]
  rfl

end
end Koala6971.TrimBank.Window2421.Transport
end Pack

section Pack
/- The image of every admissible coefficient row in a residue quotient belongs
   to one common finite-dimensional span. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

namespace Koala6971.TrimBank.Window2421.Transport
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_3
open K1_13_4_2_3_1 (grade)
open Fees
noncomputable section

variable {R : Type} [CommRing R] [Algebra Geom R]
def jetSpan (φ : RawRow →ₐ[Geom] R) (C : ℕ) (α : Geom) (z : GenericSeed) :=
  Submodule.span Geom (localJets C (tau φ α) (lift φ z)
     (φ (MvPolynomial.X 0)) (φ (MvPolynomial.X 1)) (φ (MvPolynomial.X 2)))

def toJets (φ : RawRow →ₐ[Geom] R) (C : ℕ) (α : Geom) (N D : Polynomial Geom) :
    PhysicalRow →ₗ[Geom] R :=
  (LinearMap.mulLeft Geom ((lift φ ((e D)⁻¹))^C)).comp
    (normalized φ α (e N / e D)).toLinearMap

theorem toJets_mem (φ : RawRow →ₐ[Geom] R) (C : ℕ) (α : Geom)
    {N D : Polynomial Geom} (hd : D ≠ 0)
    (hn : N.natDegree ≤ 1) (hm : D.natDegree ≤ 1)
    (hx : Polynomial.X ∣ N) (hnz : N ≠ 0) (h0 : D.eval 0 ≠ 0)
    (F : PhysicalRow) (fit : Caps box F ∧ seedDegree F ≤ C) (clip : clipped F) :
    toJets φ C α N D F ∈ jetSpan φ C α (e N/e D) := by
  classical
  obtain ⟨⟨a,b,ha⟩,⟨v,w,hv⟩⟩ := affine_seed hd hn hm hx hnz h0
  have ha' := congrArg (lift φ) ha
  have hv' := congrArg (lift φ) hv
  simp only [map_add, map_mul, lift_u] at ha' hv'
  rw [MvPolynomial.as_sum F, map_sum]
  apply Submodule.sum_mem
  intro m hmem
  obtain ⟨hj,ho,_,_⟩ := K1_13_4_2_3_2.support_bounds fit.1 hmem
  have hs := (MvPolynomial.monomial_le_degreeOf none hmem).trans fit.2
  have hc := clip m hmem
  change (lift φ ((e D)⁻¹))^C *
    normalized φ α (e N/e D) (MvPolynomial.monomial m (F.coeff m)) ∈ _
  rw [normalized_monomial]
  exact generated (tau φ α) (lift φ (e N/e D)) (φ (MvPolynomial.X 0))
    (φ (MvPolynomial.X 1)) (φ (MvPolynomial.X 2)) C (m (some 0)) (m (some 1))
    (m (some 2)) (m none) hs hj ho hc (lift φ ((e D)⁻¹)) (lift φ (e Polynomial.X))
    ⟨a,b,ha'⟩ ⟨v,w,hv'⟩ (coeff φ) (coeff_C φ) α (coeff_X φ α) _

theorem toJets_zero (φ : RawRow →ₐ[Geom] R) (C : ℕ) (α : Geom)
    (N D : Polynomial Geom) (hd : D ≠ 0) (F : PhysicalRow) (hz : toJets φ C α N D F = 0) :
    normalized φ α (e N/e D) F = 0 := by
  have hn := (map_ne_zero_iff e (IsFractionRing.injective (Polynomial Geom) GenericSeed)).mpr hd
  have hu : IsUnit (lift φ ((e D)⁻¹)) := (inv_ne_zero hn).isUnit.map (lift φ)
  exact (hu.pow C).mul_right_eq_zero.mp hz

end
end Koala6971.TrimBank.Window2421.Transport
end Pack

section Pack
/- The separable-root product and deformation below reuse the proof from
   Ranks85 in proximity-prize PR 829. The local rank argument is independent
   of its weighted tests. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

namespace Koala6971.TrimBank.Window2421
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_3
open Fees Transport
open scoped BigOperators
noncomputable section

def LocalBound (C : ℕ) : Prop :=
  ∀ {R : Type} [CommRing R] [Algebra Geom R] (t seedZ A D E : R), t^9047 = 0 →
    Module.Finite Geom (Submodule.span Geom (localJets C t seedZ A D E)) ∧
    Module.finrank Geom (Submodule.span Geom (localJets C t seedZ A D E)) ≤ poleFee C

private abbrev quo {S : Type} [CommRing S] (I : Ideal S) := S ⧸ I

theorem simple_bound {Γ s} (P : PoleData Γ s) (L : ResidueChart P)
    (C : ℕ) (V : Submodule Geom PhysicalRow) [Module.Finite Geom V]
    (known : LocalBound C)
    (fit : ∀ F ∈ V, Caps box F ∧ seedDegree F ≤ C)
    (clip : ∀ F ∈ V, clipped F) (α : Geom) (hr : P.H.IsRoot α)
    (hs : P.H.derivative.eval α ≠ 0) :
    codimIn V (poleCondition P L box (localPole α)) ≤ poleFee C := by
  classical
  obtain ⟨N,D,hD,hn,hd,hx,hnz,h0,hnorm⟩ := Koala6984.Normalize.normalization P L α hr hs
  let ringRaw : CommRing RawRow := inferInstance
  let J : Ideal RawRow := Ideal.span {((MvPolynomial.C (localPole α) : RawRow)^9047)}
  let R := quo (S := RawRow) J
  let φ : RawRow →ₐ[Geom] R := Ideal.Quotient.mkₐ Geom J
  have ht : tau φ α ^ 9047 = 0 := by
    rw [tau, ← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_refl _))
  let f := (toJets φ C α N D).comp V.subtype
  let W := poleCondition P L box (localPole α)
  have hker : LinearMap.ker f ≤ W.comap V.subtype := by
    intro F hf
    apply (hnorm box F.val).mpr
    have hz := toJets_zero φ C α N D hD F.val (LinearMap.mem_ker.mp hf)
    exact Ideal.mem_span_singleton.mp ((Ideal.Quotient.eq_zero_iff_mem (I := J)).mp hz)
  have him : LinearMap.range f ≤ jetSpan φ C α (e N/e D) := by
    rintro y ⟨F,rfl⟩
    exact toJets_mem φ C α hD hn hd hx hnz h0 F.val (fit F.val F.property) (clip F.val F.property)
  obtain ⟨fin,hb⟩ := known (tau φ α) (Transport.lift φ (e N/e D))
    (φ (MvPolynomial.X 0)) (φ (MvPolynomial.X 1)) (φ (MvPolynomial.X 2)) ht
  let : Module.Finite Geom (jetSpan φ C α (e N/e D)) := fin
  have hrange : Module.finrank Geom (LinearMap.range f) ≤ poleFee C :=
    (Submodule.finrank_mono him).trans hb
  have he := (V.equivSubtypeMap (W.comap V.subtype)).finrank_eq
  rw [Submodule.map_comap_subtype] at he
  have hkerle : Module.finrank Geom (LinearMap.ker f) ≤ Module.finrank Geom (W.comap V.subtype) :=
    Cardinal.toNat_le_toNat (Submodule.rank_mono hker)
      ((Submodule.rank_le (W.comap V.subtype)).trans_lt (Module.rank_lt_aleph0 Geom ↥V))
  have heq := LinearMap.finrank_range_add_finrank_ker (K := Geom) (V := ↥V) (V₂ := R) f
  change codimIn V W ≤ _
  unfold codimIn
  omega

theorem separable_bound {Γ s} (P : PoleData Γ s) (L : ResidueChart P)
    (C : ℕ) (V : Submodule Geom PhysicalRow) [Module.Finite Geom V]
    (known : LocalBound C)
    (fit : ∀ F ∈ V, Caps box F ∧ seedDegree F ≤ C)
    (clip : ∀ F ∈ V, clipped F) (hsep : P.H.Separable) :
    codimIn V (poleCondition P L box (liftX P.H)) ≤ P.H.natDegree * poleFee C := by
  classical
  let T : Finset Geom := ⟨P.H.roots, Polynomial.nodup_roots hsep⟩
  have hcard : T.card = P.H.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hroot (α : Geom) (hα : α ∈ T) : P.H.IsRoot α :=
    (Polynomial.mem_roots P.monic.ne_zero).mp hα
  have hprod : (∏ α ∈ T, localPole α) = liftX P.H := by
    have he : (∏ α ∈ T, (Polynomial.X - Polynomial.C α)) = P.H :=
      ((IsAlgClosed.splits P.H).eq_prod_roots_of_monic P.monic).symm
    change _ = Polynomial.mapRingHom (algebraMap Geom GenericSeed) P.H
    rw [← he, map_prod]
    simp [localPole]
  let W : Geom → Submodule Geom PhysicalRow := fun α => poleCondition P L box (localPole α)
  have hlocal (α : Geom) (hα : α ∈ T) : codimIn V (W α) ≤ poleFee C := by
    apply simple_bound P L C V known fit clip α (hroot α hα)
    exact hsep.eval₂_derivative_ne_zero (RingHom.id Geom) (hroot α hα)
  have hsub : T.inf W ≤ poleCondition P L box (liftX P.H) := by
    intro F hF
    have hd (α : Geom) (hα : α ∈ T) :
        (MvPolynomial.C (localPole α) : RawRow) ^ ((box.b + box.j)) ∣ restore P L F := by
      have hle : T.inf W ≤ W α := Finset.inf_le hα
      exact (mem_poleCondition P L box _ _).mp (hle hF)
    have hcop (α β : Geom) (hne : α ≠ β) :
        IsCoprime ((MvPolynomial.C (localPole α) : RawRow) ^ ((box.b + box.j)))
          ((MvPolynomial.C (localPole β) : RawRow) ^ ((box.b + box.j))) := by
      apply IsCoprime.pow
      apply IsCoprime.map (f := MvPolynomial.C)
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (sub_ne_zero.mpr ((FaithfulSMul.algebraMap_injective Geom GenericSeed).ne hne)).isUnit
    have h := Finset.prod_dvd_of_coprime (t := T) (fun α _ β _ hne => hcop α β hne) hd
    rw [Finset.prod_pow, ← map_prod (MvPolynomial.C : Polynomial GenericSeed →+* RawRow), hprod] at h
    exact (mem_poleCondition P L box _ _).mpr h
  have hdim := codim_finset_inf_le V T W (poleFee C) hlocal
  rw [hcard] at hdim
  exact (codim_antitone V hsub).trans hdim

theorem pole_of_local {Γ s} (P : PoleData Γ s) (L : ResidueChart P)
    (C : ℕ) (V : Submodule Geom PhysicalRow) [hV : Module.Finite Geom V]
    (known : LocalBound C)
    (fit : ∀ F ∈ V, Caps box F ∧ seedDegree F ≤ C)
    (clip : ∀ F ∈ V, clipped F) :
    codimIn V (poleCondition P L box (liftX P.H)) ≤ P.H.natDegree * poleFee C := by
  have deform : K1_13_4_2.c4 :=
    K1_13_4_2_4.of_children K1_13_4_2_4_1.proof K1_13_4_2_4_2.proof
  apply deform Γ s P L box V _ hV
  intro P' L' _ hdeg hsep
  rw [← hdeg]
  exact separable_bound P' L' C V known fit clip hsep

#print axioms pole_of_local
end
end Koala6971.TrimBank.Window2421
end Pack

section Pack
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

namespace Koala6971.TrimBank.Window2421
noncomputable section
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_3
open Fees

theorem pole_bound {Γ s} (P : PoleData Γ s) (L : ResidueChart P)
    (C : ℕ) (V : Submodule Geom PhysicalRow)
    [Module.Finite Geom V] (hC : C = 10297 ∨ C = 14433)
    (fit : ∀ F ∈ V, Caps box F ∧ seedDegree F ≤ C)
    (clip : ∀ F ∈ V, clipped F) :
    codimIn V (poleCondition P L box (liftX P.H)) ≤ P.H.natDegree * poleFee C := by
  refine pole_of_local P L C V ?_ fit clip
  intro R _ _ t seedZ A D E ht
  exact local_rank Geom C hC t seedZ A D E ht

#print axioms pole_bound
end
end Koala6971.TrimBank.Window2421
end Pack
