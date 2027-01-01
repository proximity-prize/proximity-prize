import ProximityPrize.SubmissionLower.PageRush18
import ProximityPrize.SubmissionLower.Iris7112
import ProximityPrize.SubmissionLower.PricePages7114
import ProximityPrize.SubmissionLower.QuinticSupply
import ProximityPrize.SubmissionLower.QuinticBooks3
import ProximityPrize.SubmissionLower.QuinticBooks2
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
section
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Gauss MvPolynomial Koala73.Geometry Module JetVolume7111.Graph
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
namespace Sextic
/-- Clear once at the smaller of the two available vertical degrees. -/
def clearing (d w j δ : ℕ) := min w (d+j+δ)
def width (d w j δ : ℕ) := min (w-2*j+(δ-j)) (d-j+2*δ)
theorem clearance {d w j δ : ℕ} (hj : j ≤ d) (hw : 2*j ≤ w) :
    2*j ≤ clearing d w j δ ∧ clearing d w j δ - 2*j + (δ-j) ≤ width d w j δ := by
  unfold clearing width
  omega
def increment (a b : ℕ) : Fin 3 → ℕ := ![11,2*a,2*b]
def divisor (a b : ℕ) : Fin 3 → ℕ := ![5,a,b]
def ceiling (d w A B a b : ℕ) : Fin 3 → ℕ := ![d+5*w,A+a*w,B+b*w]
theorem size {d w j δ : ℕ} (hj : j ≤ d) (hw : 2*j ≤ w) (A B a b : ℕ) (x : Fin 3) :
    ceiling d (clearing d w j δ) A B a b x - j * increment a b x + (δ-j)*divisor a b x ≤
      ceiling (d-j) (width d w j δ) A B a b x := by
  obtain ⟨hle,hwid⟩ := clearance (δ:=δ) hj hw
  have one (n : ℕ) :
      n * clearing d w j δ + (δ-j)*n ≤ j * (2*n) + n * width d w j δ := by
    have hm := Nat.mul_le_mul_left n hwid
    rw [Nat.mul_add, Nat.mul_sub] at hm
    have hs := Nat.mul_le_mul_left n hle
    rw [mul_comm (δ-j),show j*(2*n)=n*(2*j) by ring]
    omega
  fin_cases x
  · simp [ceiling,increment,divisor]
    omega
  · simp [ceiling,increment,divisor]
    have hone := one a
    have := Nat.mul_le_mul_left a hle
    rw [show a*(2*j)=j*(2*a) by ring] at this
    omega
  · simp [ceiling,increment,divisor]
    have hone := one b
    have := Nat.mul_le_mul_left b hle
    rw [show b*(2*j)=j*(2*b) by ring] at this
    omega
/-- The two tag coordinates use a single base-p expansion. -/
theorem collapse_size {A B p : ℕ} (ha : A < p) (x : ℕ) (hb : B < x) :
    A + p*B < p*x := by
  have h : p*(B+1) ≤ p*x := Nat.mul_le_mul_left p hb
  rw [Nat.mul_add,mul_one] at h
  omega
theorem excess {n τ C j k m cut : ℕ} (hc : 0 < C)
    (ht : n < τ*m + C*j) (hk : τ*cut + C*k ≤ n) (hj : j ≤ k) :
    C*(k-j) < τ*(m-cut) := by
  rw [Nat.mul_sub,Nat.mul_sub]
  have hh := Nat.mul_le_mul_left C hj
  omega
end Sextic
end Iris71.Geo.Radial
end
end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Finset
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
local notation "η" => algebraMap V₃ Scalar
namespace Sextic
variable {L T : V₃} {Q F : R} {d w A B a b j δ U k : ℕ}
def atom (L T : V₃) (U : ℕ) (e : Fin 5 →₀ ℕ) :=
  MvPolynomial.X 0 ^ e 0 * T ^ e 1 * MvPolynomial.X 1 ^ e 3 * MvPolynomial.X 2 ^ e 4 * L ^ (U-(e 1+2*e 2))
def project (L T : V₃) (U : ℕ) : R →ₗ[Ω] Polynomial V₃ :=
  (MvPolynomial.basisMonomials (Fin 5) Ω).constr Ω fun e =>
    Polynomial.C (atom L T U e) * Polynomial.X ^ (e 2)
theorem monomial_project (L T : V₃) (U : ℕ) (e : Fin 5 →₀ ℕ) (c : Ω) :
    project L T U (monomial e c) =
      Polynomial.C (C c * atom L T U e) * Polynomial.X ^ (e 2) := by
  have he : monomial e c = c • (monomial e 1 : R) := by
    rw [smul_monomial,smul_eq_mul,mul_one]
  have h : project L T U (monomial e 1) = Polynomial.C (atom L T U e) * Polynomial.X ^ (e 2) := by
    simpa only [project,coe_basisMonomials] using
      (MvPolynomial.basisMonomials (Fin 5) Ω).constr_basis Ω
        (fun e => Polynomial.C (atom L T U e) * Polynomial.X ^ (e 2)) e
  rw [he,map_smul,h,Algebra.smul_def,map_mul,mul_assoc]
  rfl
theorem project_degree (L T : V₃) (U : ℕ) (Q : R) :
    (project L T U Q).natDegree ≤ degreeOf 2 Q := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  conv_lhs => rw [as_sum Q,map_sum,Polynomial.finsetSum_coeff]
  refine sum_eq_zero fun e he => ?_
  rw [monomial_project,Polynomial.coeff_C_mul_X_pow]
  have h : e 2 < n := lt_of_le_of_lt (monomial_le_degreeOf 2 he) hn
  split <;> first | rfl | omega
def topSize (a b : ℕ) : Fin 3 → ℕ := ![6,a,b]
theorem atom_bound {e : Fin 5 →₀ ℕ} (c : Ω) (x : Fin 3)
    (hl : ∀ x, degreeOf x L ≤ divisor a b x) (ht : ∀ x, degreeOf x T ≤ topSize a b x)
    (he : e 0 + e 1 + e 2 ≤ d) (hw : e 1 + 2 * e 2 ≤ U) (ha : e 3 ≤ A) (hb : e 4 ≤ B) :
    degreeOf x (C c * atom L T U e) + e 2 * increment a b x ≤ ceiling d U A B a b x := by
  unfold atom
  refine (Nat.add_le_add ((degreeOf_mul_le x _ _).trans (Nat.add_le_add (degreeOf_C _ _).le
      ((degreeOf_mul_le x _ _).trans (Nat.add_le_add
      ((degreeOf_mul_le x _ _).trans (Nat.add_le_add
      ((degreeOf_mul_le x _ _).trans (Nat.add_le_add
      ((degreeOf_mul_le x _ _).trans (Nat.add_le_add
        (degreeOf_pow_le _ _ _) ((degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left _ (ht x)))))
        (degreeOf_pow_le _ _ _))) (degreeOf_pow_le _ _ _)))
        ((degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left _ (hl x))))))) (le_refl _)).trans ?_
  · have hmul (n : ℕ) : e 1*n+(U-(e 1+2*e 2))*n+e 2*(2*n) = n*U := by
      rw [show e 2*(2*n) = (2*e 2)*n by ring,← Nat.add_mul,← Nat.add_mul,
        show e 1 + (U-(e 1+2*e 2)) + 2*e 2 = U by omega,mul_comm]
    have h₁ := hmul a
    have h₂ := hmul b
    fin_cases x <;> simp [degreeOf_X,divisor,topSize,increment,ceiling] <;> omega
theorem project_bound (hq : Dims Q d w A B) (hk : degreeOf 2 Q ≤ j+δ)
    (hl : ∀ x, degreeOf x L ≤ divisor a b x) (ht : ∀ x, degreeOf x T ≤ topSize a b x)
    (x : Fin 3) (n : ℕ)
    (hn : (project L T (clearing d w j δ) Q).coeff n ≠ 0) :
    degreeOf x ((project L T (clearing d w j δ) Q).coeff n) + n * increment a b x ≤
      ceiling d (clearing d w j δ) A B a b x := by
  let U := clearing d w j δ
  have formula : (project L T U Q).coeff n =
      ∑ e ∈ Q.support, (project L T U (monomial e (Q.coeff e))).coeff n := by
    conv_lhs => rw [as_sum Q,map_sum,Polynomial.finsetSum_coeff]
  rw [formula] at hn ⊢
  have hterm (e : Fin 5 →₀ ℕ) (he : e ∈ Q.support) :
      degreeOf x (C (Q.coeff e) * atom L T U e) + e 2 * increment a b x ≤ ceiling d U A B a b x := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hq e he
    have hz := (monomial_le_degreeOf 2 he).trans hk
    exact atom_bound _ _ hl ht h₁ (le_min h₂ (by omega)) h₃ h₄
  obtain ⟨e,he,he'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  rw [monomial_project,Polynomial.coeff_C_mul_X_pow] at he'
  have hz : n = e 2 := by split at he' <;> first | contradiction | omega
  have hm : n * increment a b x ≤ ceiling d U A B a b x := by
    rw [hz]
    exact le_trans (Nat.le_add_left _ _) (hterm _ he)
  refine (Nat.le_sub_iff_add_le hm).mp ((degreeOf_sum_le _ _ _).trans (Finset.sup_le ?_))
  intro f hf
  rw [monomial_project,Polynomial.coeff_C_mul_X_pow]
  split
  · have h : f 2 = n := by omega
    have h' := hterm f hf
    rw [h] at h'
    exact Nat.le_sub_of_add_le h'
  simp
end Sextic
end Iris71.Geo.Radial
end
end
section
set_option maxHeartbeats 2100000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Finset
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
local notation "η" => algebraMap V₃ Scalar
namespace Sextic
variable {F Q : R} {L T : V₃} {d w A B j δ U : ℕ}
def inject (F : R) : V₃ →+* Root F := (AdjoinRoot.of (plane F)).comp η
theorem inject_ne [Fact (Irreducible (plane F))] (hl : L ≠ 0) : inject F L ≠ 0 := by
  exact (map_ne_zero_iff (AdjoinRoot.of (plane F)) (AdjoinRoot.of (plane F)).injective).mpr
    ((map_ne_zero_iff η (IsFractionRing.injective V₃ Scalar)).mpr hl)
theorem vertical_var (F : R) (i : Fin 5) :
    vertical F (MvPolynomial.X i) = ![Polynomial.C (inject F (MvPolynomial.X 0)),Polynomial.C (AdjoinRoot.root (plane F)),
      Polynomial.X,Polynomial.C (inject F (MvPolynomial.X 1)),Polynomial.C (inject F (MvPolynomial.X 2))] i := by
  by_cases hi : i = 2
  · subst i
    change (unpack 2 (MvPolynomial.X 2)).map (residue F) = Polynomial.X
    rw [unpack,aeval_X,if_pos rfl,Polynomial.map_X]
  rw [vertical_free _ (degreeOf_X_of_ne (Ne.symm hi))]
  change Polynomial.C (AdjoinRoot.mk (plane F) (plane (MvPolynomial.X i))) = _
  rw [plane_X]
  fin_cases i <;> first | rfl | exact False.elim (hi rfl)
theorem vertical_const (F : R) (c : Ω) :
    vertical F (C c) = Polynomial.C (inject F (C c)) := by
  rw [vertical_free _ (degreeOf_C ..)]
  change Polynomial.C (AdjoinRoot.mk (plane F) (plane (algebraMap Ω R c))) = _
  rw [plane.commutes]
  change Polynomial.C (AdjoinRoot.of (plane F) (algebraMap Ω Scalar c)) = _
  rw [IsScalarTower.algebraMap_apply Ω V₃ Scalar]
  rfl
theorem vertical_monomial (F : R) (e : Fin 5 →₀ ℕ) (c : Ω) :
    vertical F (monomial e c) =
      Polynomial.C (inject F (C c) * inject F (MvPolynomial.X 0)^e 0 * AdjoinRoot.root (plane F)^e 1 *
        inject F (MvPolynomial.X 1)^e 3 * inject F (MvPolynomial.X 2)^e 4) * Polynomial.X^e 2 := by
  rw [monomial_eq,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Fin.prod_univ_five]
  simp only [map_mul,map_pow,vertical_var,vertical_const,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val,Matrix.cons_val_succ]
  ring
private theorem scalars {E : Type} [Field E] (l t y : E) (hl : l ≠ 0) (h : l*y=t)
    (r s : ℕ) (hs : r+2*s ≤ U) :
    t^r*l^(U-(r+2*s)) = l^U*y^r*((l^2)⁻¹)^s := by
  have hh : l^U = l^(U-(r+2*s))*l^r*(l^2)^s := by
    rw [← pow_mul,← pow_add,← pow_add,show U-(r+2*s)+r+2*s=U by omega]
  have hn := pow_ne_zero s (pow_ne_zero 2 hl)
  rw [← h,hh,mul_pow,inv_pow]
  field_simp
theorem project_monomial_eq [Fact (Irreducible (plane F))]
    (e : Fin 5 →₀ ℕ) (c : Ω) (hl : L ≠ 0)
    (hr : inject F L * AdjoinRoot.root (plane F) = inject F T)
    (hu : e 1+2*e 2 ≤ U) :
    ((project L T U (monomial e c)).map η).map (AdjoinRoot.of (plane F)) =
      Polynomial.C (inject F L ^ U) *
      (vertical F (monomial e c)).comp (Polynomial.C ((inject F L ^ 2)⁻¹) * Polynomial.X) := by
  rw [monomial_project,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,
    Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,vertical_monomial,
    Polynomial.mul_comp,Polynomial.C_comp,Polynomial.pow_comp,Polynomial.X_comp]
  change Polynomial.C (inject F (C c * atom L T U e)) * Polynomial.X ^ (e 2) = _
  have key := scalars _ _ _ (inject_ne hl) hr (e 1) (e 2) hu
  rw [atom]
  simp only [map_mul,map_pow,mul_pow]
  have h := congrArg (Polynomial.C : Root F →+* Polynomial (Root F)) key
  simp only [map_mul,map_pow] at h
  linear_combination Polynomial.C (inject F (C c)) * Polynomial.C (inject F (MvPolynomial.X 0))^e 0 *
    Polynomial.C (inject F (MvPolynomial.X 1))^e 3 * Polynomial.C (inject F (MvPolynomial.X 2))^e 4 * Polynomial.X^e 2 * h
theorem project_eq [Fact (Irreducible (plane F))]
    (hq : Dims Q d w A B) (hk : degreeOf 2 Q ≤ j+δ) (hl : L ≠ 0)
    (hr : inject F L * AdjoinRoot.root (plane F) = inject F T) :
    ((project L T (clearing d w j δ) Q).map η).map (AdjoinRoot.of (plane F)) =
      Polynomial.C (inject F L ^ clearing d w j δ) *
      (vertical F Q).comp (Polynomial.C ((inject F L ^ 2)⁻¹) * Polynomial.X) := by
  rw [as_sum Q,map_sum,Polynomial.map_sum,Polynomial.map_sum,map_sum,Polynomial.sum_comp,Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => project_monomial_eq e _ hl hr ?_
  have h := (hq e he).1
  have hz := (monomial_le_degreeOf 2 he).trans hk
  exact le_min (hq e he).2.1 (by omega)
end Sextic
end Iris71.Geo.Radial
end
end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
local notation "η" => algebraMap V₃ Scalar
namespace Sextic
variable {F Q : R} {L T U W : V₃} {a b : ℕ}
def pull : R →ₐ[Ω] V₃ :=
  aeval ![MvPolynomial.X 0,0,0,MvPolynomial.X 1,MvPolynomial.X 2]
lemma pull_eq (h₁ : degreeOf 1 Q = 0) (h₂ : degreeOf 2 Q = 0) :
    rename baseSlots (pull Q) = Q := by
  apply MvPolynomial.hom_congr_vars (f₁:=((rename baseSlots).comp pull).toRingHom)
    (f₂:=RingHom.id R) (p₁:=Q) _ _ rfl
  · ext c : 1
    exact ((rename baseSlots).comp pull).commutes c
  intro i hi _
  have hi' := mem_vars_iff_degreeOf_ne_zero.mp hi
  change rename baseSlots (pull (MvPolynomial.X i)) = MvPolynomial.X i
  rw [pull,aeval_X]
  fin_cases i
  · exact rename_X _ 0
  · exact (hi' h₁).elim
  · exact (hi' h₂).elim
  · exact rename_X _ 1
  exact rename_X _ 2
theorem split_linear (h : Dims Q 6 1 a b) :
    ∃ L T : V₃, Q = rename baseSlots L * MvPolynomial.X 1 + rename baseSlots T ∧
      (∀ x, degreeOf x L ≤ divisor a b x) ∧ (∀ x, degreeOf x T ≤ topSize a b x) := by
  let f := unpack 1 Q
  let v := fun i => pull (f.coeff i)
  have hv (i) : rename baseSlots (v i) = f.coeff i :=
    pull_eq (unpack_clean ..) (Nat.eq_zero_of_le_zero ((h.unpackV (i:=i)).bound.trans (by omega)))
  have hx : f.natDegree ≤ 1 := (unpack_degree ..).trans
    (degreeOf_le_iff.mpr fun e he => by have := (h e he).2.1;omega)
  have dim (i : ℕ) (x : Fin 3) : degreeOf x (v i) ≤ (![6-i,a,b] : Fin 3 → ℕ) x := by
    rw [←degreeOf_rename_of_injective base_inj,hv,degreeOf_le_iff]
    intro e he
    obtain ⟨hd,_,ha,hb⟩ := h.unpackV (i:=i) e he
    fin_cases x
    · change e 0 ≤ 6-i
      omega
    · exact ha
    exact hb
  refine ⟨v 1,v 0,?_,dim 1,dim 0⟩
  have hp := congrArg (Polynomial.eval (MvPolynomial.X (1 : Fin 5) : R))
    (Polynomial.eq_X_add_C_of_natDegree_le_one hx)
  rw [hv,hv]
  simpa only [f,unpack_at,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_X] using hp
lemma residue_base (F : R) (v : V₃) :
    residue F (rename baseSlots v) = inject F v := by
  induction v using MvPolynomial.induction_on with
  | C c =>
    rw [rename_C]
    exact Polynomial.C_injective (by rw [←vertical_free _ (degreeOf_C ..),vertical_const])
  | add f g hf hg => rw [map_add,map_add,map_add,hf,hg]
  | mul_X f i hf =>
    rw [map_mul,map_mul,hf,map_mul,rename_X]
    congr 1
    change AdjoinRoot.mk (plane F) (plane (MvPolynomial.X _)) = _
    rw [plane_X]
    fin_cases i <;> rfl
lemma eval_base (z : Fin 5 → Ω) (v : V₃) :
    aeval z (rename baseSlots v) = aeval (basePoint z) v := by
  have h : (aeval z).comp (rename (R:=Ω) baseSlots) = aeval (basePoint z) := by
    ext i : 1
    rw [AlgHom.comp_apply,rename_X,aeval_X,aeval_X]
    fin_cases i <;> rfl
  exact DFunLike.congr_fun h v
lemma pderiv1_base (v : V₃) : pderiv 1 (rename baseSlots v) = 0 := by
  induction v using MvPolynomial.induction_on with
  | C c => rw [rename_C,pderiv_C]
  | add f g hf hg => rw [map_add,map_add,hf,hg,add_zero]
  | mul_X f i hf =>
    have h : baseSlots i ≠ 1 := by fin_cases i <;> decide
    rw [map_mul,rename_X,pderiv_mul,hf,pderiv_X_of_ne h,zero_mul,mul_zero,add_zero]
lemma base_lead (h : Q = rename baseSlots L * MvPolynomial.X 1 + rename baseSlots T) :
    pderiv 1 Q = rename baseSlots L := by
  rw [h,map_add,pderiv_mul,pderiv_X_self,pderiv1_base,pderiv1_base]
  ring
lemma eq_root (hp : F ∣ Q) (h : Q = rename baseSlots L * MvPolynomial.X 1 + rename baseSlots T) :
    inject F L * AdjoinRoot.root (plane F) = inject F (-T) := by
  have he : residue F F = 0 := AdjoinRoot.mk_eq_zero.mpr (dvd_refl _)
  have hh := map_dvd (residue F) hp
  rw [he,zero_dvd_iff,h,map_add,map_mul,residue_base,residue_base] at hh
  rw [map_neg]
  have hx : residue F (MvPolynomial.X 1) = AdjoinRoot.root (plane F) := by
    change AdjoinRoot.mk (plane F) (plane (MvPolynomial.X 1)) = _
    rw [plane_X]
    rfl
  exact eq_neg_of_add_eq_zero_left (by rw [←hx];exact hh)
end Sextic
end Iris71.Geo.Radial
end
end
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Flow Ruling
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
local notation "η" => algebraMap V₃ Scalar
namespace Sextic
variable {F : R} {H : Raw} {G : Root F} {L T U W : V₃} {a b : ℕ}
/-- If the lifted plane is L Y₁ + T, its coefficient derivative is U Y₁ + W. -/
def numerator (L T U W : V₃) :=
  T*L*U + T*L*pderiv 0 T - W*L^2 - T^2*pderiv 0 L
lemma diff_top (ht : ∀ x, degreeOf x T ≤ topSize a b x) (x : Fin 3) :
    degreeOf x (pderiv 0 T) ≤ divisor a b x := by
  fin_cases x
  · have h : degreeOf 0 T ≤ 6 := ht 0
    exact (degreeOf_pderiv_le_sub_one _ _).trans (Nat.sub_le_sub_right h 1)
  · exact (deriv_degree 1 0 T).trans (ht 1)
  exact (deriv_degree 2 0 T).trans (ht 2)
theorem numerator_bound (hl : ∀ x, degreeOf x L ≤ divisor a b x)
    (ht : ∀ x, degreeOf x T ≤ topSize a b x)
    (hu : ∀ x, degreeOf x U ≤ divisor a b x) (hw : ∀ x, degreeOf x W ≤ topSize a b x) (x : Fin 3) :
    degreeOf x (numerator L T U W) ≤ degreeOf x L + increment a b x := by
  have key : topSize a b x + divisor a b x = increment a b x := by
    fin_cases x <;> simp [divisor,topSize,increment,two_mul]
  have hmid (v : V₃) (hv : degreeOf x v ≤ divisor a b x) :
      degreeOf x (T*L*v) ≤ degreeOf x L + increment a b x := by
    have hh := degreeOf_mul_le x T L
    have := ht x
    exact (degreeOf_mul_le x _ _).trans (by omega)
  refine (degreeOf_sub_le _ _ _).trans (max_le ((degreeOf_sub_le _ _ _).trans (max_le
    ((degreeOf_add_le _ _ _).trans (max_le (hmid _ (hu x)) (hmid _ (diff_top ht x)))) ?_)) ?_)
  · have h₀ := hl x
    have h₁ := hw x
    have h₂ := degreeOf_pow_le x L 2
    exact (degreeOf_mul_le x _ _).trans (by omega)
  · by_cases h : degreeOf 0 L = 0
    · have hz : pderiv 0 L = 0 :=
        pderiv_eq_zero_of_notMem_vars (fun hm => mem_vars_iff_degreeOf_ne_zero.mp hm h)
      simp [hz]
    have h₀ := ht x
    have h₁ := degreeOf_pow_le x T 2
    have h₂ := deriv_degree x 0 L
    have h₃ := degreeOf_pderiv_le_sub_one 0 L
    refine (degreeOf_mul_le x _ _).trans ?_
    fin_cases x <;> simp [topSize,increment] at h₀ h₁ h₂ ⊢ <;> omega
lemma bottom_eq (h : includeRaw H = rename baseSlots L * MvPolynomial.X 1 + rename baseSlots T) :
    botH H = rename baseSlots (2*L) := by
  have he : botH H = 2*pderiv 1 (includeRaw H) := by
    rw [botH,Flow.slope,map_mul,map_ofNat,includeRaw,pderiv_map]
  rw [he,base_lead h,map_mul,map_ofNat]
theorem numerator_eval [Fact (Irreducible (plane F))]
    (h : includeRaw H = rename baseSlots L * MvPolynomial.X 1 + rename baseSlots T)
    (h' : includeRaw (pderivX H) = rename baseSlots U * MvPolynomial.X 1 + rename baseSlots W)
    (hr : inject F L * AdjoinRoot.root (plane F) = inject F (-T)) :
    inject F (numerator L T U W) = -(inject F L ^ 2 * residue F (topH H)) := by
  have hd : topH H = includeRaw (pderivX H) + MvPolynomial.X 1 * pderiv 0 (includeRaw H) := by
    rw [topH,drift,map_add,map_mul,show includeRaw (MvPolynomial.X 1) = MvPolynomial.X 1 from map_X ..,
      includeRaw,pderiv_map]
  have hx : residue F (MvPolynomial.X 1) = AdjoinRoot.root (plane F) := by
    change AdjoinRoot.mk (plane F) (plane (MvPolynomial.X 1)) = _
    rw [plane_X]
    rfl
  have d₀ (v : V₃) : pderiv 0 (rename baseSlots v) = rename baseSlots (pderiv 0 v) :=
    pderiv_rename base_inj 0 v
  rw [hd,h',h,map_add (pderiv 0),pderiv_mul,d₀,d₀,pderiv_X_of_ne (by decide : (1 : Fin 5) ≠ 0)]
  rw [map_neg] at hr
  have he : inject F T = -(inject F L * AdjoinRoot.root (plane F)) := by rw [hr,neg_neg]
  simp only [numerator,map_mul,map_pow,map_sub,map_add,map_zero,residue_base,hx,he]
  ring
structure Data (F : R) [Fact (Irreducible (plane F))] (H : Raw) (G : Root F) (a b : ℕ) (L T den num : V₃) : Prop where
  lead : L ≠ 0
  live : den ≠ 0
  cop : IsRelPrime den num
  root : inject F L * AdjoinRoot.root (plane F) = inject F T
  graph : (inject F L ^ 2)⁻¹ * AdjoinRoot.of (plane F) (η num / η den) = G
  regular : ∀ z, Regular F (jetH H) (botH H) z → aeval (basePoint z) den ≠ 0
  lead_bound : ∀ x, degreeOf x L ≤ divisor a b x
  top_bound : ∀ x, degreeOf x T ≤ topSize a b x
  den_bound : ∀ x, degreeOf x den ≤ divisor a b x
  num_bound : ∀ x, degreeOf x num ≤ degreeOf x den + increment a b x
theorem rational_graph [Fact (Irreducible (plane F))]
    (law : Law F (jetH H) (topH H) (botH H) G) (hf : F ∣ includeRaw H) (hh : Flow.Fits H 6 1 a b) :
    ∃ L T den num : V₃, Data F H G a b L T den num := by
  obtain ⟨L,T,h,hl,ht⟩ := split_linear (dims_raw hh)
  have h' : Flow.Fits (pderivX H) 6 1 a b := fun e he => hh e (support_pderivX_subset _ he)
  obtain ⟨U,W,hs,hu,hw⟩ := split_linear (dims_raw h')
  have hr := eq_root hf h
  have hn := numerator_eval h hs hr
  have hb := bottom_eq h
  have hd := law.bottom_ne
  rw [hb,residue_base] at hd
  have hm : (2:V₃)*L ≠ 0 := by intro hz;rw [hz,map_zero] at hd;contradiction
  have hL := right_ne_zero_of_mul hm
  have hnum := numerator_bound hl ht hu hw
  obtain ⟨den,num,g,hcop,hden,hN⟩ :=
    UniqueFactorizationMonoid.exists_reduced_factors _ hm (numerator L T U W)
  have hgd : g*den ≠ 0 := by rwa [hden]
  have hg := left_ne_zero_of_mul hgd
  have hde := right_ne_zero_of_mul hgd
  have hhg (x : Fin 3) : degreeOf x g + degreeOf x den = degreeOf x L := by
    rw [←degreeOf_mul_eq hg hde,hden,degreeOf_mul_eq (left_ne_zero_of_mul hm) hL,
      show (2:V₃)=C (2:Ω) by rw [map_ofNat],degreeOf_C,zero_add]
  refine ⟨L,-T,den,num,hL,hde,hcop,hr,?_,?_,hl,fun x => by rw [degreeOf_neg]; exact ht x,?_,?_⟩
  · have hbal := law.balance.equation
    rw [hb,residue_base] at hbal
    have h₀ : inject F L ≠ 0 := inject_ne hL
    have h₁ : inject F den ≠ 0 := inject_ne hde
    have h₂ : inject F g ≠ 0 := inject_ne hg
    rw [map_div₀]
    change (inject F L ^ 2)⁻¹ * (inject F num / inject F den) = G
    apply mul_left_cancel₀ (pow_ne_zero 2 h₀)
    rw [mul_inv_cancel_left₀ (pow_ne_zero _ h₀),div_eq_iff h₁]
    apply mul_left_cancel₀ h₂
    rw [←map_mul,hN,hn,neg_mul_eq_mul_neg,←hbal,←hden,map_mul]
    ring
  · intro z hz
    have hactive := hz.active
    rw [hb,eval_base,←hden,map_mul] at hactive
    exact right_ne_zero_of_mul hactive
  · intro x
    have := hhg x
    have := hl x
    omega
  intro x
  by_cases he : num = 0
  · simp [he]
  have hh' := hnum x
  rw [←hN,degreeOf_mul_eq hg he] at hh'
  have := hhg x
  omega
end Sextic
end Iris71.Geo.Radial
end
end
section
set_option maxHeartbeats 2100000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Sextic
open Gauss Polynomial Koala73.Geometry Atlas71.Multi
open MvPolynomial (degreeOf)
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
local notation "η" => algebraMap V₃ Scalar
private lemma unscale {E : Type} [Field E] {j : ℕ} {v t a b g : E} {Q H : Polynomial E}
    (hv : v ≠ 0) (ht : t ≠ 0) (he : a*t*g = b)
    (hp : C v * Q.comp (C t⁻¹ * Polynomial.X) = (C a * Polynomial.X - C b)^j * H) :
    (Polynomial.X - C g)^j ∣ Q := by
  have h := congrArg (fun p : Polynomial E => p.comp (C t*Polynomial.X)) hp
  have hl : C a * (C t * Polynomial.X) - C b = C (a*t)*(Polynomial.X - C g) := by
    rw [←he,map_mul,map_mul]
    ring
  have hm : C t⁻¹ * (C t * Polynomial.X) = Polynomial.X := by
    rw [←mul_assoc,←map_mul,inv_mul_cancel₀ ht,map_one,one_mul]
  rw [mul_comp,C_comp,comp_assoc,mul_comp,C_comp,X_comp,hm,comp_X,
    mul_comp,pow_comp,sub_comp,mul_comp,C_comp,X_comp,C_comp,hl,mul_pow] at h
  refine ⟨C v⁻¹ * C (a*t)^j * H.comp (C t*Polynomial.X),?_⟩
  have hn : C v ≠ 0 := (map_ne_zero_iff _ C_injective).mpr hv
  apply mul_left_cancel₀ hn
  rw [h]
  have hc : C v * C v⁻¹ = (1 : Polynomial E) := by rw [←map_mul,mul_inv_cancel₀ hv,map_one]
  linear_combination -(Polynomial.X-C g)^j*C (a*t)^j*H.comp (C t*Polynomial.X)*hc
variable {F Q : R} {H : Flow.Raw} {G : Root F} [Fact (Irreducible (plane F))]
variable {L T den num : V₃} {a b d w A B j δ k : ℕ}
theorem Data.divides (g : Data F H G a b L T den num)
    (hq : Dims Q d w A B) (hk : degreeOf 2 Q ≤ j+δ)
    (hz : ∀ i < k, JetVolume7111.Graph.jet den num i (project L T (clearing d w j δ) Q) = 0) :
    (Polynomial.X-C G)^k ∣ vertical F Q := by
  obtain ⟨M,hM⟩ := JetVolume7111.Graph.factor (P:=project L T (clearing d w j δ) Q)
    (j:=k) g.live g.cop hz
  have hp := project_eq hq hk g.lead g.root
  simp only [hM,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,map_C,map_X] at hp
  have hl : inject F L ≠ 0 := inject_ne g.lead
  have hc : inject F den * inject F L^2 * G = inject F num := by
    have hh := g.graph
    rw [map_div₀] at hh
    change (inject F L ^ 2)⁻¹ * (inject F num / inject F den) = G at hh
    rw [←hh,mul_assoc,mul_inv_cancel_left₀ (pow_ne_zero _ hl),mul_div_cancel₀ _ (inject_ne g.live)]
  exact unscale (pow_ne_zero _ hl) (pow_ne_zero _ hl) hc hp.symm
end Iris71.Geo.Radial.Sextic
end
end
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
namespace Sextic
def dims (d w A B a b k j : ℕ) := ceiling (d-j) (width d w j (k-j)) A B a b
def charge (d w A B a b k p : ℕ) (s : ℕ → ℚ) :=
  ∑ j ∈ Finset.range (k+1), let r := dims d w A B a b k j;
                             ticket (r 0) (r 1+p*r 2) (s j)
theorem Data.slice {V : Type} [AddCommGroup V] [Module Ω V] [Module.Finite Ω V]
    {F : R} {H : Flow.Raw} {G : Root F} [Fact (Irreducible (plane F))]
    {den num L T : V₃} {p i τ t c n k d w A B a b : ℕ} {μ : ℚ}
    {m : ℕ → ℕ} {u s : ℕ → ℚ} {Δ : Finset K} {Z₅ : K → Fin 5 → Ω} {Y₂ : K → Fin 2 → Ω}
    (g : Data F H G a b L T den num)
    (law : Law F (jetH H) (topH H) (botH H) G)
    (reg : ∀ z ∈ Δ, Regular F (jetH H) (botH H) (Z₅ z))
    (tag : ∀ z ∈ Δ, aeval (Z₅ z) (pderiv 3 F) ≠ 0)
    (ht : t ≤ c) (hc : c ≤ τ) (hm : ∀ j ≤ k, t*i+c*j+τ*(m j-1) < n)
    (hd : k ≤ d) (hw : 2*k ≤ w)
    (hfact : ∀ j ≤ k, (j.factorial : Ω) ≠ 0)
    (Q : V →ₗ[Ω] R) (hq : ∀ v, Dims (Q v) d w A B) (hk : ∀ v, degreeOf 2 (Q v) ≤ k)
    (hon : ∀ v, ∃ q, vertical F q = vertical F (Q v) ∧
      ∀ z ∈ Δ, WOrd (jetWeights τ t c) (Z₅ z) (F^i*q) n)
    (ha : ∀ j ≤ k, A + a*width d w j (k-j) < p)
    (he : ∀ z ∈ Δ, Z₅ z 4 = Z₅ z 3^p)
    (hy : ∀ z ∈ Δ, Y₂ z = ![Z₅ z 3,Z₅ z 0])
    (hi : Set.InjOn Y₂ (Δ:Set K)) (hprice : PointPrice Y₂ Δ μ)
    (hμ : 0 ≤ μ) (hm' : ∀ j ≤ k, 0 < m j)
    (hu : ∀ j ≤ k, 0 ≤ u j) (hl : ∀ j ≤ k, u j < 1)
    (hs : ∀ j ≤ k, μ*((1-(s j)^2)*(dims d w A B a b k j 0)) ≤ u j*m j)
    (hcut : ∀ j ≤ k, let r := dims d w A B a b k j;
                      JetVolume7111.Enhanced (r 0) ↑(r 1+p*r 2) (m j) (s j) (cost (u j)) Δ.card (u j)) :
    let P := (project L T (min w (d+k))).comp Q
    (finrank Ω (LinearMap.range P):ℚ) ≤ charge d w A B a b k p s := by
  let P := (project L T (min w (d+k))).comp Q
  have hp (v) : (P v).natDegree ≤ k := (project_degree _ _ _ (Q v)).trans (hk v)
  refine joint_slice (p:=p) (s:=s) (u:=u) (m:=m) g.live g.cop P hp (increment a b)
    (ceiling d (min w (d+k)) A B a b) (divisor a b) (dims d w A B a b k)
    g.den_bound g.num_bound ?_ ?_ ha he hy (fun z hz => g.regular _ (reg z hz)) ?_
    hi hprice hμ hm' hu hl hs hcut
  · intro v x l
    simpa only [P,LinearMap.comp_apply,clearing,Nat.add_zero,Nat.zero_add] using
      project_bound (j:=0) (δ:=k) (hq v) (by simpa using hk v) g.lead_bound g.top_bound x l
  · intro j hj x
    have h := size (δ:=k-j) (hj.trans hd) (by omega : 2*j ≤ w) A B a b x
    rw [clearing,add_assoc d j _,Nat.add_sub_of_le hj] at h
    exact h
  intro j hj v hjets z hz
  have hk' : degreeOf 2 (Q v) ≤ 0+k := by simpa using hk v
  obtain ⟨M,hM⟩ := g.divides (j:=0) (δ:=k) (k:=j) (hq v) hk'
    (by simpa only [P,LinearMap.comp_apply,clearing,Nat.add_zero] using hjets)
  have hscale := project_eq (j:=0) (δ:=k) (hq v) hk' g.lead g.root
  simp only [clearing,Nat.add_zero] at hscale
  obtain ⟨q,heq,hwq⟩ := hon v
  rw [←heq] at hscale hM
  exact law.scaled_order (reg z hz) (tag z hz) ht hc (hwq z hz) (hm j hj)
    (le_max_left (degreeOf 2 q) k) hM (hj.trans (le_max_right _ _))
    (hfact j hj) g.live g.lead ((hp v).trans (Nat.add_sub_of_le hj).symm.le)
    (le_min (by omega) (by omega) : 2*j ≤ min w (d+k)) g.graph hscale
end Sextic
end Iris71.Geo.Radial
end
end
end
section
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000
noncomputable section
namespace Iris71.Geo.Radial.Sextic
set_option backward.isDefEq.respectTransparency false
section
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
section
variable{P:Ideal R}{d w A B d₀ w₀ i j n:ℕ}{F Q J D N:R}{G:Root F}
section
structure Tray where
 x:ℕ
 y:ℕ
 a:ℕ
 b:ℕ
 A:ℕ
 B:ℕ
 capD:ℕ
 capW:ℕ
def tray(F:R)(A B d₀ w₀:ℕ):Tray:=
 ⟨planeX F,planeY F,planeA F,planeB F,A,B,d₀,w₀⟩
def allowed(q:Tray)(i j:ℕ)(e:Vector5):Prop:=
 e 0+e 1+e 2+q.x*i+j≤q.capD ∧
 e 1+2*e 2+q.y*i+2*j≤q.capW ∧
 e 3+q.a*i<q.A∧e 4+q.b*i<q.B
def bin(q:Tray)(i j:ℕ):System:=
 restrictSupport Ω {e | allowed q i j e}
variable{q:Tray}{e:Vector5}
theorem mem_bin:Q∈bin q i j↔ ∀e∈Q.support,allowed q i j e:=by
 rw[bin,mem_restrictSupport_iff]
 exact⟨fun h e he=>h he,fun h _ he=>h _ he⟩
instance bin_finite (q:Tray) (i j:ℕ):Module.Finite Ω (bin q i j):=by
 have:=(box_good slots Ω q.capD q.capW ![q.A,q.B]).2
 apply Submodule.finiteDimensional_of_le (S₂:=boxSpace slots Ω q.capD q.capW ![q.A,q.B])
 intro Q hQ
 rw[boxSpace,mem_restrictSupport_iff]
 intro e he
 obtain⟨h₁,h₂,h₃,h₄⟩:=mem_bin.mp hQ _ he
 refine⟨show e 0+e 1+e 2≤q.capD by omega,show e 1+2*e 2≤q.capW by omega,?_⟩
 intro k;fin_cases k
 · exact(Nat.le_add_right (e 3) _).trans h₃.le
 exact(Nat.le_add_right (e 4) _).trans h₄.le
theorem mem_bin_weight(hn:Q≠0):
  Q∈bin q i j↔wt (jetF slots) Q+q.x*i+j≤q.capD ∧
   wt (idxF slots) Q+q.y*i+2*j≤q.capW ∧
   degreeOf 3 Q+q.a*i<q.A∧degreeOf 4 Q+q.b*i<q.B:=by
 rw[mem_bin]
 constructor
 · intro h
   have he:=support_nonempty.mpr hn
   obtain⟨u,hu,eu⟩:=exists_mem_eq_sup _ he (jetF slots)
   obtain⟨v,hv,ev⟩:=exists_mem_eq_sup _ he (idxF slots)
   obtain⟨s,hs,es⟩:=exists_mem_eq_sup _ he (fun e:Vector5=>e 3)
   obtain⟨t,ht,et⟩:=exists_mem_eq_sup _ he (fun e:Vector5=>e 4)
   rw[wt,eu,wt,ev,degreeOf_eq_sup,es,degreeOf_eq_sup,et]
   exact⟨(h u hu).1,(h v hv).2.1,(h s hs).2.2.1,(h t ht).2.2.2⟩
 rintro ⟨hx,hy,ha,hb⟩ e he
 exact⟨le_trans (Nat.add_le_add_right (Nat.add_le_add_right (le_sup (f:=jetF slots) he) _) _) hx,
  le_trans (Nat.add_le_add_right (Nat.add_le_add_right (le_sup (f:=idxF slots) he) _) _) hy,
  lt_of_le_of_lt (Nat.add_le_add_right (monomial_le_degreeOf 3 he) _) ha,
  lt_of_le_of_lt (Nat.add_le_add_right (monomial_le_degreeOf 4 he) _) hb⟩
theorem mul_bin(p:PlaneLaw P F d):
  F*Q∈bin (tray F A B d₀ w₀) i j↔Q∈bin (tray F A B d₀ w₀) (i+1) j:=by
 by_cases h:Q=0
 · simp[h]
 rw[mem_bin_weight (mul_ne_zero p.prime.ne_zero h),mem_bin_weight h,wt,wt,
  sup_weight_mul_field _ (jetF_add slots) p.prime.ne_zero h,
  sup_weight_mul_field _ (idxF_add slots) p.prime.ne_zero h,
  degreeOf_mul_eq p.prime.ne_zero h,degreeOf_mul_eq p.prime.ne_zero h]
 simp only[tray,planeX,planeA,planeB,wt,Nat.mul_succ]
 have hi:=p.index
 unfold wt at hi
 omega
end
section
variable{q:Tray}{e:Vector5}{U:System}
/- SexticSplit -/
section
def fringe(q:Tray)(i j:ℕ):System:=
 bin q i 0⊓restrictSupport Ω {e | e 2<j}
instance fringe_finite (q:Tray) (i j:ℕ):Module.Finite Ω (fringe q i j):=
 Submodule.finiteDimensional_of_le (show fringe q i j≤bin q i 0 from inf_le_left)
theorem low_degree(hn:Q≠0)(h:Q∈fringe q i j):degreeOf 2 Q<j:=by
 rw[degreeOf_eq_sup]
 obtain⟨u,hu,eu⟩:=exists_mem_eq_sup _ (support_nonempty.mpr hn) (fun e:Vector5=>e 2)
 rw[eu]
 exact(mem_restrictSupport_iff Ω).mp h.2 hu
theorem cut_disjoint(q:Tray)(i j:ℕ)(U:System):
  fringe q i j⊓times (MvPolynomial.X 2^j) U= ⊥ := by
 apply eq_bot_iff.mpr
 rintro _ ⟨h,Q,hQ,rfl⟩
 by_cases hn:MvPolynomial.X 2^j*Q=0
 · exact hn
 have he:=low_degree hn h
 rw[degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
  degreeOf_pow_eq _ _ _ (X_ne_zero _),degreeOf_X,ite_eq_left rfl,mul_one] at he
 omega
theorem allowed_step:
  allowed q i 0 (e+Finsupp.single 2 j)↔allowed q i j e:=by
 simp[allowed]
 omega
theorem mono_bin(h:allowed q i j e)(c:Ω):monomial e c∈bin q i j:=by
 intro d hd
 have:=support_monomial_subset hd
 rwa[mem_singleton.mp this]
theorem split_jet(q:Tray)(i j:ℕ):
  fringe q i j⊔times (MvPolynomial.X 2^j) (bin q i j)=bin q i 0:=by
 apply le_antisymm
 · refine sup_le inf_le_left ?_
   rintro _ ⟨Q,hQ,rfl⟩
   rw[LinearMap.mulLeft_apply,as_sum Q,Finset.mul_sum]
   apply Submodule.sum_mem
   intro e he
   rw[mul_comm,←monomial_add_single]
   exact mono_bin (allowed_step.mpr (mem_bin.mp hQ e he)) _
 intro Q hQ
 rw[as_sum Q]
 apply Submodule.sum_mem
 intro e he
 have ha:=mem_bin.mp hQ e he
 by_cases hl:e 2<j
 · refine Submodule.mem_sup_left ⟨mono_bin ha _,(mem_restrictSupport_iff Ω).mpr ?_⟩
   intro d hd
   rwa[mem_singleton.mp (support_monomial_subset hd)]
 apply Submodule.mem_sup_right
 let e':=e-Finsupp.single 2 j
 have hd:e'+Finsupp.single 2 j=e:=tsub_add_cancel_of_le
  (Finsupp.single_le_iff.mpr (le_of_not_gt hl))
 have h':allowed q i j e':=allowed_step.mp (by rwa[hd])
 refine⟨_,mono_bin h' (Q.coeff e),?_⟩
 rw[LinearMap.mulLeft_apply,mul_comm,←monomial_add_single,hd]
end
/- SexticRank -/
section
theorem success_le(p:PlaneLaw P F d)(hu:U≤bin (tray F A B d₀ w₀) 0 0)(i:ℕ):
  successive U F i≤bin (tray F A B d₀ w₀) i 0:=by
 induction i with
 | zero=>rwa[success_zero]
 | succ i ih=>exact fun _ h=>(mul_bin p).mp (ih (success_step.mp h))
end
end
end
/- IrisRadialMass -/
section
variable{P:Ideal R}{d w A B i j n:ℕ}{F Q J D N:R}{G:Root F}
variable{q:Tray}{e:Vector5}{U:System}
def ShelfBox(q:Tray)(i j:ℕ):=
 Shelf (q.capD+1-q.x*i-j) (q.capW+1-q.y*i-2*j)×Fin (q.A-q.a*i)×Fin (q.B-q.b*i)
instance (q:Tray) (i j:ℕ):Fintype (ShelfBox q i j):=by
 unfold ShelfBox;infer_instance
def toShelf(q:Tray)(i j:ℕ)(e: ↥({e | allowed q i j e}:Set Vector5)):ShelfBox q i j:=by
 have h:allowed q i j e.val:=e.property
 unfold allowed at h
 refine⟨⟨⟨e.val 2,by omega⟩,⟨e.val 1,by dsimp only;omega⟩,⟨e.val 0,by dsimp only;omega⟩⟩,
  ⟨e.val 3,?_⟩,⟨e.val 4,?_⟩⟩
 · omega
 omega
def ofShelf(q:Tray)(i j:ℕ)(z:ShelfBox q i j): ↥({e | allowed q i j e}:Set Vector5):=by
 rcases z with ⟨⟨⟨w,hw⟩,⟨v,hv⟩,⟨u,hu⟩⟩,⟨a,ha⟩,⟨b,hb⟩⟩
 refine⟨Finsupp.equivFunOnFinite.symm ![u,v,w,a,b],?_⟩
 change u+v+w+q.x*i+j≤q.capD∧v+2*w+q.y*i+2*j≤q.capW ∧
  a+q.a*i<q.A∧b+q.b*i<q.B
 dsimp only at hv hu
 omega
def shelfEquiv(q:Tray)(i j:ℕ):
  ↥({e | allowed q i j e}:Set Vector5) ≃ ShelfBox q i j where
 toFun:=toShelf q i j
 invFun:=ofShelf q i j
 left_inv:=by
  intro e
  apply Subtype.ext
  ext k
  fin_cases k<;>rfl
 right_inv:=by
  rintro ⟨⟨⟨w,hw⟩,⟨v,hv⟩,⟨u,hu⟩⟩,⟨a,ha⟩,⟨b,hb⟩⟩
  rfl
theorem bin_six(q:Tray)(i j:ℕ):
  6*finrank Ω (bin q i j)=jets6 (q.capD+1-q.x*i-j) (q.capW+1-q.y*i-2*j)*(q.A-q.a*i)*(q.B-q.b*i):=by
 let:=Fintype.ofEquiv _ (shelfEquiv q i j).symm
 rw[bin,finrank_eq_card_basis (basisRestrictSupport Ω _),
  Fintype.card_congr (shelfEquiv q i j)]
 unfold ShelfBox
 rw[Fintype.card_prod,shelf_card,
  Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,jets6_formula]
 ring
end
end
section
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Module
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 15000
lemma take_left(S T U:System)(hd:S⊓T= ⊥)(hu:U≤S⊔T):
  ∃Q:U →ₗ[Ω] R, ∀v,Q v∈S∧(v:R)-Q v∈T:=by
 have pick (v:U):∃q:R,q∈S∧(v:R)-q∈T:=by
  obtain⟨q,hq,r,hr,he⟩:=Submodule.mem_sup.mp (hu v.property)
  exact⟨q,hq,by rw[←he,add_sub_cancel_left];exact hr⟩
 choose q hq hr using pick
 have unique (v:U) (r:R) (h:r∈S) (h':(v:R)-r∈T):q v=r:=by
  have hm:q v-r∈S⊓T:=
   ⟨S.sub_mem (hq v) h,by have ha:=T.sub_mem h' (hr v);rw[sub_sub_sub_cancel_left] at ha;exact ha⟩
  rw[hd,Submodule.mem_bot] at hm
  exact sub_eq_zero.mp hm
 have add (x y:U):q (x+y)=q x+q y:=by
  apply unique _ _ (S.add_mem (hq x) (hq y))
  rw[Submodule.coe_add,add_sub_add_comm]
  exact T.add_mem (hr x) (hr y)
 have smul (c:Ω) (x:U):q (c•x)=c•q x:=by
  apply unique _ _ (S.smul_mem c (hq x))
  rw[Submodule.coe_smul_of_tower,←smul_sub]
  exact T.smul_mem c (hr x)
 exact⟨⟨⟨q,add⟩,smul⟩,fun v=>⟨hq v,hr v⟩⟩
variable{F:R}{H:Flow.Raw}{G:Root F} [Fact (Irreducible (plane F))]
variable{L T den num:V₃}{a b d w A B k i:ℕ}
theorem Data.project_kernel(g:Data F H G a b L T den num)
  (law:Law F (jetH H) (topH H) (botH H) G)
  {Q:R}(hq:Dims Q d w A B)(hk:degreeOf 2 Q≤k)
  (hz:project L T (min w (d+k)) Q=0):F∣Q:=by
 have hp:=project_eq (j:=0) (δ:=k) hq (by simpa using hk) g.lead g.root
 simp only[clearing,Nat.add_zero,hz,Polynomial.map_zero] at hp
 have hl:inject F L≠0:=inject_ne g.lead
 have hc:=(map_ne_zero_iff Polynomial.C Polynomial.C_injective).mpr
  (pow_ne_zero (min w (d+k)) hl)
 have he:=(mul_eq_zero.mp hp.symm).resolve_left hc
 have eq:=congrArg (fun f:Polynomial (Root F)=>
  f.comp (Polynomial.C (inject F L^2)*Polynomial.X)) he
 have hm:Polynomial.C ((inject F L^2)⁻¹) *
   (Polynomial.C (inject F L^2)*Polynomial.X)=Polynomial.X:=by
  rw[←mul_assoc,←map_mul,inv_mul_cancel₀ (pow_ne_zero _ hl),map_one,one_mul]
 simp only[Polynomial.comp_assoc,Polynomial.mul_comp,Polynomial.C_comp,Polynomial.X_comp,
  hm,Polynomial.comp_X,Polynomial.zero_comp] at eq
 exact vertical_dvd law.prime law.free law.balance.positive eq
lemma vertical_sub{v q:R}{V:System}(law:Law F (jetH H) (topH H) (botH H) G)
  (h:v-q∈times F V):vertical F v=vertical F q:=by
 obtain⟨r,_,hr⟩:=h
 change F*r=v-q at hr
 have hzero:residue F F=0:=AdjoinRoot.mk_eq_zero.mpr (dvd_refl _)
 rw[←sub_eq_zero,←map_sub,←hr,map_mul,vertical_free _ law.free,hzero,map_zero,zero_mul]
end
section
variable{F:R}{H:Flow.Raw}{G:Root F} [Fact (Irreducible (plane F))]
variable{L T den num:V₃}{a b d w A B k i j n d₀ w₀:ℕ}
variable{U:System}{P:Ideal R}
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
theorem Data.kernel_bound(g:Data F H G a b L T den num)
  (law:Law F (jetH H) (topH H) (botH H) G)
  (S:System)[Module.Finite Ω S][Module.Finite Ω (successive U F (i+1))]
  (hs:S≤ successive U F i)
  (Q:S →ₗ[Ω] R)(hq:∀v,Dims (Q v) d w A B)(hk:∀v,degreeOf 2 (Q v)≤k)
  (he:∀v:S,vertical F (v:R)=vertical F (Q v)):
  let φ:=(project L T (min w (d+k))).comp Q
  finrank Ω S≤finrank Ω (successive U F (i+1))+finrank Ω (LinearMap.range φ):=by
 let φ:=(project L T (min w (d+k))).comp Q
 have hc:(LinearMap.ker φ).map S.subtype≤times F (successive U F (i+1)):=by
  rintro _ ⟨v,hv,rfl⟩
  have hz:=g.project_kernel law (hq v) (hk v) (show φ v=0 from hv)
  have hv₀:vertical F (v:R)=0:=by
   obtain⟨r,hr⟩:=hz
   have hf:residue F F=0:=AdjoinRoot.mk_eq_zero.mpr (dvd_refl _)
   rw[he,hr,map_mul,vertical_free _ law.free,hf,map_zero,zero_mul]
  obtain⟨q,hq'⟩:=vertical_dvd law.prime law.free law.balance.positive hv₀
  exact⟨q,success_step.mpr (by rw[←hq'];exact hs v.property),hq'.symm⟩
 have hu:=Submodule.finrank_mono hc
 rw[rank_times law.prime.ne_zero,←(Submodule.equivMapOfInjective S.subtype
  S.subtype_injective (LinearMap.ker φ)).finrank_eq] at hu
 change _≤_+finrank Ω (LinearMap.range φ)
 rw[←φ.finrank_range_add_finrank_ker,add_comm]
 exact Nat.add_le_add_right hu _
theorem step_bound(law:Law F (jetH H) (topH H) (botH H) G)(l:PlaneLaw P F d)
  (hu:U≤bin (tray F A B d₀ w₀) 0 0)(i j:ℕ)(M:ℚ)
  (hcost:∀(S:System)[Module.Finite Ω S],S≤ successive U F i →
   ∀Q:S →ₗ[Ω] R,(∀v,Q v∈fringe (tray F A B d₀ w₀) i j) →
   (∀v:S,vertical F (v:R)=vertical F (Q v)) →
   (finrank Ω S:ℚ)≤finrank Ω (successive U F (i+1))+M):
  let q:=tray F A B d₀ w₀
  (finrank Ω (successive U F i):ℚ)-finrank Ω (successive U F (i+1)) ≤
   (finrank Ω (bin q i j):ℚ)-finrank Ω (bin q (i+1) j)+M:=by
 let q:=tray F A B d₀ w₀
 let V:=times (MvPolynomial.X 2^j) (bin q (i+1) j)
 let T:=fringe q i j⊔times F V
 let B₀:=bin q i 0
 have hi:=success_le l hu i
 have hu₀:=Submodule.finiteDimensional_of_le hi
 have hu₁:=Submodule.finiteDimensional_of_le (success_le l hu (i+1))
 have h₀:times F V≤times (MvPolynomial.X 2^j) (bin q i j):=by
  rintro _ ⟨_,⟨Q,hQ,rfl⟩,rfl⟩
  exact⟨F*Q,(mul_bin l).mpr hQ,mul_left_comm ..⟩
 have h₁:T⊔successive U F i≤B₀:=sup_le
  ((sup_le_sup_left h₀ _).trans_eq (split_jet q i j)) hi
 have h₂:=Submodule.finrank_mono h₁
 have h₄:=Submodule.finrank_sup_add_finrank_inf_eq T (successive U F i)
 have h₅:=Submodule.finrank_sup_add_finrank_inf_eq (fringe q i j) (times F V)
 have h₆:=Submodule.finrank_sup_add_finrank_inf_eq (fringe q i j)
  (times (MvPolynomial.X 2^j) (bin q i j))
 have h₇:=le_antisymm ((inf_le_inf_left (fringe q i j) h₀).trans_eq
  (cut_disjoint _ _ _ _)) bot_le
 let S:=T⊓successive U F i
 obtain⟨Q,hQ⟩:=take_left _ _ S h₇ inf_le_left
 have h₃:=hcost S inf_le_right Q (fun v=>(hQ v).1) (fun v=>vertical_sub law (hQ v).2)
 rw[h₇,finrank_bot,add_zero,rank_times law.prime.ne_zero] at h₅
 have hw:(MvPolynomial.X 2:R)^j≠0:=pow_ne_zero _ (X_ne_zero _)
 rw[cut_disjoint,finrank_bot,add_zero,split_jet,rank_times hw] at h₆
 dsimp only[V] at h₅
 rw[rank_times hw] at h₅
 have hdim:finrank Ω (successive U F i)+finrank Ω (bin q (i+1) j) ≤
   finrank Ω S+finrank Ω (bin q i j):=by
  dsimp only[S,T,B₀,V,q] at *
  omega
 have hr:=Nat.cast_le (α:=ℚ) |>.mpr hdim
 simp only[Nat.cast_add] at hr
 change (finrank Ω (successive U F i):ℚ)-finrank Ω (successive U F (i+1)) ≤
   (finrank Ω (bin q i j):ℚ)-finrank Ω (bin q (i+1) j)+M
 linarith only[hr,h₃]
end
end
section
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
def Tray.depth(q:Tray)(i:ℕ):=q.capD-q.x*i
def Tray.room(q:Tray)(i:ℕ):=q.capW-q.y*i
def Tray.left(q:Tray)(i:ℕ):=q.A-q.a*i-1
def Tray.right(q:Tray)(i:ℕ):=q.B-q.b*i-1
def Tray.sizes(q:Tray)(i k j:ℕ):=
 dims (q.depth i) (q.room i) (q.left i) (q.right i) q.a q.b k j
def strip(q:Tray)(i j:ℕ):ℚ:=(finrank Ω (bin q i j):ℚ)-finrank Ω (bin q (i+1) j)
/-- The numerical tests use only the tag and jet dimensions, the two lower
bounds on the tag orders, the common tangent weight and the point price. -/
structure Row(q:Tray) (i τ t c n p M:ℕ) (μ:ℚ) where
 k:ℕ
 m:ℕ→ℕ
 u:ℕ→ℚ
 s:ℕ→ℚ
 hd:k≤q.depth i
 hw:2*k≤q.room i
 hx:∀j≤k,(j.factorial:Ω)≠0
 ht:∀j≤k,t*i+c*j+τ*(m j-1)<n
 ha:∀j≤k,q.sizes i k j 1<p
 hm:∀j≤k,0< m j
 hu:∀j≤k,0≤u j
 hl:∀j≤k,u j<1
 hs:∀j≤k,μ*((1-(s j)^2)*(q.sizes i k j 0))≤u j*m j
 cut:∀j≤k,let r:=q.sizes i k j;
  JetVolume7111.Enhanced (r 0) ↑(r 1+p*r 2) (m j) (s j) (cost (u j)) M (u j)
variable{F:R}{H:Flow.Raw}{G:Root F} [Fact (Irreducible (plane F))]
variable{L T den num:V₃}{d A B i τ t c n p M d₀ w₀ k:ℕ}
variable{μ:ℚ}{q:Tray}{U:System}{P:Ideal R}
variable{Δ:Finset K}{Z₅:K→Fin 5→Ω}{Y₂:K→Fin 2→Ω}
def Row.pay(r:Row q i τ t c n p M μ):=
 charge (q.depth i) (q.room i) (q.left i) (q.right i) q.a q.b r.k p r.s
lemma fringe_size{v:R}(hv:v∈fringe q i (k+1)):
  Dims v (q.depth i) (q.room i) (q.left i) (q.right i)∧degreeOf 2 v≤k:=by
 constructor
 · intro e he
   obtain⟨h₁,h₂,h₃,h₄⟩:=mem_bin.mp hv.1 e he
   unfold Tray.depth Tray.room Tray.left Tray.right
   omega
 rw[degreeOf_le_iff]
 intro e he
 exact Nat.le_of_lt_succ ((mem_restrictSupport_iff Ω).mp hv.2 he)
theorem Data.step(g:Data F H G (planeA F) (planeB F) L T den num)
  (law:Law F (jetH H) (topH H) (botH H) G)(l:PlaneLaw P F d)
  (reg:∀z∈Δ,Regular F (jetH H) (botH H) (Z₅ z))
  (tag:∀z∈Δ,aeval (Z₅ z) (pderiv 3 F)≠0)
  (ht:t≤c)(hc:c≤τ)(he:∀z∈Δ,Z₅ z 4=Z₅ z 3^p)
  (hy:∀z∈Δ,Y₂ z= ![Z₅ z 3,Z₅ z 0])(hi:Set.InjOn Y₂ (Δ:Set K))
  (hprice:PointPrice Y₂ Δ μ)(hμ:0≤μ)
  (hU:U≤bin (tray F A B d₀ w₀) 0 0)
  (hon:∀v∈U, ∀z∈Δ,WOrd (jetWeights τ t c) (Z₅ z) v n)
  (r:Row (tray F A B d₀ w₀) i τ t c n p Δ.card μ):
  (finrank Ω (successive U F i):ℚ)-finrank Ω (successive U F (i+1)) ≤
   strip (tray F A B d₀ w₀) i (r.k+1)+r.pay:=by
 have hfin:=Submodule.finiteDimensional_of_le (success_le l hU (i+1))
 refine step_bound law l hU i (r.k+1) r.pay ?_
 intro S inst hs Q hq hv
 have hd:=fun v=>(fringe_size (hq v)).1
 have hk:=fun v=>(fringe_size (hq v)).2
 have hproj:=g.slice law reg tag ht hc r.ht r.hd r.hw r.hx Q hd hk
  (fun v=>⟨(v:R),hv v,hon _ (hs v.property)⟩) r.ha he hy hi hprice hμ r.hm r.hu r.hl r.hs r.cut
 have hker:=Nat.cast_le (α:=ℚ) |>.mpr (g.kernel_bound law S hs Q hd hk hv)
 rw[Nat.cast_add] at hker
 exact hker.trans (add_le_add (le_refl _) hproj)
lemma empty_step(law:Law F (jetH H) (topH H) (botH H) G)(l:PlaneLaw P F d)
  (hU:U≤bin (tray F A B d₀ w₀) 0 0)(i:ℕ):
  (finrank Ω (successive U F i):ℚ)-finrank Ω (successive U F (i+1)) ≤
   strip (tray F A B d₀ w₀) i 0:=by
 have hfin:=Submodule.finiteDimensional_of_le (success_le l hU (i+1))
 rw[←add_zero (strip _ _ _)]
 refine step_bound law l hU i 0 0 ?_
 intro S inst hs Q hq hv
 have hsub:S≤times F (successive U F (i+1)):=by
  intro f hf
  let v:S:=⟨f,hf⟩
  have h₀:Q v=0:=by
   by_contra hn
   exact Nat.not_lt_zero _ (low_degree hn (hq v))
  have hh:vertical F f=0:=(hv v).trans (by rw[h₀,map_zero])
  obtain⟨u,hu⟩:=vertical_dvd law.prime law.free law.balance.positive hh
  exact⟨u,success_step.mpr (by rw[←hu];exact hs hf),hu.symm⟩
 have h:=Submodule.finrank_mono hsub
 rw[rank_times law.prime.ne_zero] at h
 rw[add_zero]
 exact_mod_cast h
end
section
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Module Finset
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
theorem bin_anti{i j k l:ℕ}(q:Tray)(hi:i≤k)(hj:j≤l):bin q k l≤bin q i j:=by
 intro Q hQ
 refine mem_bin.mpr ?_
 intro e he
 obtain⟨hx,hy,ha,hb⟩:=mem_bin.mp hQ _ he
 have hx':=Nat.mul_le_mul_left q.x hi
 have hy':=Nat.mul_le_mul_left q.y hi
 have ha':=Nat.mul_le_mul_left q.a hi
 have hb':=Nat.mul_le_mul_left q.b hi
 unfold allowed
 omega
lemma strip_nn(q:Tray)(i j:ℕ):0≤ strip q i j:=
 sub_nonneg.mpr (Nat.cast_le.mpr (Submodule.finrank_mono (bin_anti q (Nat.le_succ i) le_rfl)))
lemma bin_empty{q:Tray}{i j:ℕ}
  (h:q.capD<q.x*i+j∨q.capW<q.y*i+2*j∨q.A≤q.a*i∨q.B≤q.b*i):
  bin q i j= ⊥ := by
 refine le_bot_iff.mp ?_
 intro f hf
 rw[Submodule.mem_bot]
 by_contra hn
 obtain⟨e,he⟩:=support_nonempty.mpr hn
 obtain⟨h₀,h₁,h₂,h₃⟩:=mem_bin.mp hf e he
 omega
def limit(q:Tray)(i:ℕ):=min (q.depth i) (q.room i/2)
lemma strip_end(q:Tray)(i k:ℕ)(h:limit q i≤k):strip q i (k+1)=0:=by
 have he:bin q i (k+1)= ⊥ := by
  apply bin_empty
  unfold limit Tray.depth Tray.room at h
  omega
 have he':=le_bot_iff.mp ((bin_anti q (Nat.le_succ i) (le_refl (k+1))).trans_eq he)
 rw[strip,he,he',sub_self]
def pulse(a b n j:ℕ)(x:ℚ):ℚ:=
 if a+b*j≤n∧n<a+b*(j+1) then x else 0
lemma pulse_nn{x:ℚ}(hx:0≤x)(a b n j:ℕ):0≤pulse a b n j x:=by
 unfold pulse
 split<;>first | assumption | exact le_rfl
lemma pulse_sum{x:ℚ}(hx:0≤x)(a b N j:ℕ):
  (∑n∈range N,pulse a b n j x)≤b*x:=by
 unfold pulse
 rw[←sum_filter,sum_const,nsmul_eq_mul]
 refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) hx
 have h:=card_le_card (show(range N).filter (fun n=>a+b*j≤n∧n<a+b*(j+1)) ⊆
   Ico (a+b*j) (a+b*(j+1)) from fun n hn=>mem_Ico.mpr (mem_filter.mp hn).2)
 rw[Nat.card_Ico] at h
 rw[Nat.mul_succ] at h ⊢
 omega
def course(a b N n:ℕ)(x:ℕ→ℚ):ℚ:= ∑j∈range N,pulse a b n j (x j)
lemma course_nn{N:ℕ}{x:ℕ→ℚ}(hx:∀j<N,0≤x j)(a b n:ℕ):
  0≤course a b N n x:=
 sum_nonneg fun j hj=>pulse_nn (hx j (mem_range.mp hj)) _ _ _ _
lemma course_sum{N:ℕ}{x:ℕ→ℚ}(hx:∀j<N,0≤x j)(a b H:ℕ):
  (∑n∈range H,course a b N n x)≤b * ∑j∈range N,x j:=by
 unfold course
 rw[sum_comm,mul_sum]
 exact sum_le_sum fun j hj=>pulse_sum (hx j (mem_range.mp hj)) a b H j
lemma course_le{a b n j N:ℕ}{x:ℕ→ℚ}(hx:∀j<N,0≤x j)
  (hj:j<N)(hl:a+b*j≤n)(hu:n<a+b*(j+1)):x j≤course a b N n x:=by
 have hh:=single_le_sum (f:=fun t=>pulse a b n t (x t))
  (fun t ht=>pulse_nn (hx t (mem_range.mp ht)) _ _ _ _) (mem_range.mpr hj)
 exact le_trans (by simp[pulse,hl,hu]) hh
def upfront(q:Tray)(i a c n:ℕ):=
 pulse 0 a n 0 (strip q i 0)+course a c (limit q i) n (fun j=>strip q i (j+1))
lemma early{q:Tray}{i a c n:ℕ}(h:n<a):
  strip q i 0≤upfront q i a c n:=by
 unfold upfront
 have h₁:=course_nn (N:=limit q i) (x:=fun j=>strip q i (j+1))
  (fun _ _=>strip_nn _ _ _) a c n
 exact le_add_of_le_of_nonneg (by simp[pulse,h]) h₁
lemma late{q:Tray}{i a c n:ℕ}(hc:0<c)(h:a≤n):
  strip q i (min (limit q i) ((n-a)/c)+1)≤upfront q i a c n:=by
 unfold upfront
 refine le_add_of_nonneg_of_le (pulse_nn (strip_nn ..) ..) ?_
 by_cases h₀:limit q i≤(n-a)/c
 · rw[min_eq_left h₀,strip_end q i _ le_rfl]
   exact course_nn (fun _ _=>strip_nn _ _ _) _ _ _
 rw[min_eq_right (le_of_not_ge h₀)]
 refine course_le (fun _ _=>strip_nn _ _ _) (lt_of_not_ge h₀) ?_ ?_
 · have:=Nat.mul_div_le (n-a) c
   omega
 have ha:=Nat.mod_add_div (n-a) c
 have hb:=Nat.mod_lt (n-a) hc
 rw[Nat.mul_succ]
 omega
end
section
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
section
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
def start(i τ t cut:ℕ):=t*i+τ*cut
def residual(q:Tray)(i τ t c cut R₀ n:ℕ)(B:ℕ→ℕ→ℚ):=
 ∑j∈range (limit q i+1),course (start i τ t cut+c*j) τ R₀ n (B j)
structure Pricing(q:Tray) (i τ t c cut p M R₀:ℕ) (μ:ℚ) (B:ℕ→ℕ→ℚ):Prop where
 nonneg:∀j≤limit q i, ∀m<R₀,0≤B j m
 rows:∀n,start i τ t cut≤n→ ∃r:Row q i τ t c (n+1) p M μ,
  r.k=min (limit q i) ((n-start i τ t cut)/c)∧r.pay≤residual q i τ t c cut R₀ n B
variable{F:R}{H:Flow.Raw}{G:Root F} [Fact (Irreducible (plane F))]
variable{L T den num:V₃}{d A B i τ t c n p M d₀ w₀ k cut R₀ I₀:ℕ}
variable{μ:ℚ}{q:Tray}{U:System}{P:Ideal R}
variable{Δ:Finset K}{Z₅:K→Fin 5→Ω}{Y₂:K→Fin 2→Ω}
def amount(q:Tray)(i τ t c cut R₀ n:ℕ)(B:ℕ→ℕ→ℚ):=
 upfront q i (start i τ t cut) c n+residual q i τ t c cut R₀ n B
theorem Data.level(g:Data F H G (planeA F) (planeB F) L T den num)
  (law:Law F (jetH H) (topH H) (botH H) G)(l:PlaneLaw P F d)
  (reg:∀z∈Δ,Regular F (jetH H) (botH H) (Z₅ z))
  (tag:∀z∈Δ,aeval (Z₅ z) (pderiv 3 F)≠0)
  (hc₀:0<c)(ht:t≤c)(hc:c≤τ)(he:∀z∈Δ,Z₅ z 4=Z₅ z 3^p)
  (hy:∀z∈Δ,Y₂ z= ![Z₅ z 3,Z₅ z 0])(hi:Set.InjOn Y₂ (Δ:Set K))
  (hprice:PointPrice Y₂ Δ μ)(hμ:0≤μ)
  (hU:U≤bin (tray F A B d₀ w₀) 0 0)
  (hon:∀v∈U, ∀z∈Δ,WOrd (jetWeights τ t c) (Z₅ z) v (n+1))
  (hend:bin (tray F A B d₀ w₀) I₀ 0= ⊥)
  (b:ℕ→ℕ→ℕ→ℚ)
  (hpay:∀i<I₀,Pricing (tray F A B d₀ w₀) i τ t c cut p Δ.card R₀ μ (b i)):
  (finrank Ω U:ℚ)≤ ∑i∈range I₀,amount (tray F A B d₀ w₀) i τ t c cut R₀ n (b i):=by
 have hs:=le_bot_iff.mp ((success_le l hU I₀).trans_eq hend)
 let rank:=fun i=>(finrank Ω (successive U F i):ℚ)
 have ht₀:(finrank Ω U:ℚ)= ∑i∈range I₀,(rank i-rank (i+1)):=by
  rw[sum_range_sub']
  unfold rank
  rw[success_zero,hs,finrank_bot,Nat.cast_zero,sub_zero]
 rw[ht₀]
 apply sum_le_sum
 intro i hi'
 have pr:=hpay i (mem_range.mp hi')
 unfold amount
 by_cases h:n<start i τ t cut
 · refine(empty_step law l hU i).trans (le_add_of_le_of_nonneg (early h) ?_)
   exact sum_nonneg fun j hj=>
    course_nn (pr.nonneg j (Nat.le_of_lt_succ (mem_range.mp hj))) _ _ _
 obtain⟨r,hk',hr⟩:=pr.rows n (le_of_not_gt h)
 refine(g.step law l reg tag ht hc he hy hi hprice hμ hU hon r).trans (add_le_add ?_ hr)
 rw[hk']
 exact late hc₀ (le_of_not_gt h)
end
section
set_option maxHeartbeats 2700000
set_option maxRecDepth 17000
def rankBox(q:Tray)(i j:ℕ):=(finrank Ω (bin q i j):ℚ)
def volume(q:Tray)(i R₀:ℕ)(b:ℕ→ℕ→ℚ):=
 ∑j∈range (limit q i+1), ∑m∈range R₀,b j m
lemma amount_sum{q:Tray}{i τ t c cut p M R₀:ℕ}{μ:ℚ}{b:ℕ→ℕ→ℚ}
  (pr:Pricing q i τ t c cut p M R₀ μ b)(H₀:ℕ):
  (∑n∈range H₀,amount q i τ t c cut R₀ n b) ≤
   (start i τ t cut:ℚ)*strip q i 0 +
   c*(∑j∈range (limit q 0),strip q i (j+1))+τ*volume q i R₀ b:=by
 have hlim:limit q i≤limit q 0:=by unfold limit Tray.depth Tray.room;omega
 unfold amount upfront residual volume
 rw[sum_add_distrib,sum_add_distrib]
 refine add_le_add (add_le_add (pulse_sum (strip_nn ..) ..) ?_) ?_
 · refine(course_sum (x:=fun j=>strip q i (j+1)) (N:=limit q i)
    (fun _ _=>strip_nn ..) _ _ _).trans ?_
   exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (range_mono hlim) (fun _ _ _=>strip_nn ..)) (Nat.cast_nonneg _)
 rw[sum_comm,mul_sum]
 exact sum_le_sum fun j hj=>
  course_sum (pr.nonneg j (Nat.le_of_lt_succ (mem_range.mp hj))) _ _ _
lemma tail_sum(q:Tray)(I₀ j:ℕ):
  ∑i∈range I₀,strip q i j≤rankBox q 0 j:=by
 change (∑i∈range I₀,(rankBox q i j-rankBox q (i+1) j))≤_
 rw[sum_range_sub']
 exact sub_le_self _ (Nat.cast_nonneg _)
lemma weighted_tail(q:Tray)(I₀:ℕ):
  ∑i∈range I₀,(i:ℚ)*strip q i 0≤ ∑i∈range I₀,rankBox q (i+1) 0:=by
 let f:=fun i=>rankBox q i 0
 have h: ∑i∈range I₀,(i:ℚ)*strip q i 0 =
   ∑i∈range I₀,((i:ℚ)*f i-((i+1:ℕ):ℚ)*f (i+1)+f (i+1)):=by
  apply sum_congr rfl
  intro i _
  change (i:ℚ)*(f i-f (i+1))=_
  push_cast
  ring
 rw[h,sum_add_distrib,sum_range_sub' (fun i=>(i:ℚ)*f i),Nat.cast_zero,zero_mul]
 exact add_le_of_nonpos_left (sub_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
def bill(q:Tray)(τ t c cut I₀ R₀:ℕ)(b:ℕ→ℕ→ℕ→ℚ):=
 t*(∑i∈range I₀,rankBox q (i+1) 0)+(τ:ℚ)*cut*rankBox q 0 0 +
 c*(∑j∈range (limit q 0),rankBox q 0 (j+1))+τ * ∑i∈range I₀,volume q i R₀ (b i)
lemma charges_sum{q:Tray}{τ t c cut p M I₀ R₀:ℕ}{μ:ℚ}{b:ℕ→ℕ→ℕ→ℚ}
  (pr:∀i<I₀,Pricing q i τ t c cut p M R₀ μ (b i))(H₀:ℕ):
  (∑n∈range H₀, ∑i∈range I₀,amount q i τ t c cut R₀ n (b i)) ≤
   bill q τ t c cut I₀ R₀ b:=by
 rw[sum_comm]
 refine(sum_le_sum (fun i hi=>amount_sum (pr i (mem_range.mp hi)) H₀)).trans ?_
 unfold bill start
 simp only[Nat.cast_add,Nat.cast_mul,add_mul,sum_add_distrib,mul_assoc,←mul_sum]
 refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) le_rfl
 · exact mul_le_mul_of_nonneg_left (weighted_tail ..) (Nat.cast_nonneg _)
 · exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (tail_sum ..) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
 rw[sum_comm]
 exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ _=>tail_sum ..) (Nat.cast_nonneg _)
theorem total{F:R}{H:Flow.Raw}{G:Root F} [Fact (Irreducible (plane F))]
  {d A B τ t c p d₀ w₀ cut R₀ I₀:ℕ}{μ:ℚ}{P:Ideal R}
  {Δ:Finset K}{Z₅:K→Fin 5→Ω}{Y₂:K→Fin 2→Ω}
  (law:Law F (jetH H) (topH H) (botH H) G)(l:PlaneLaw P F d)(graph:InGraph P F H)
  (hx:planeX F=6)(hy:planeY F=1)
  (reg:∀z∈Δ,Regular F (jetH H) (botH H) (Z₅ z))
  (tag:∀z∈Δ,aeval (Z₅ z) (pderiv 3 F)≠0)
  (hc₀:0<c)(ht:t≤c)(hc:c≤τ)(he:∀z∈Δ,Z₅ z 4=Z₅ z 3^p)
  (hY:∀z∈Δ,Y₂ z= ![Z₅ z 3,Z₅ z 0])(hi:Set.InjOn Y₂ (Δ:Set K))
  (hprice:PointPrice Y₂ Δ μ)(hμ:0≤μ)
  (U:ℕ→ System)(hU:∀n,U n≤bin (tray F A B d₀ w₀) 0 0)
  (hon:∀n, ∀v∈U n, ∀z∈Δ,WOrd (jetWeights τ t c) (Z₅ z) v (n+1))
  (hend:bin (tray F A B d₀ w₀) I₀ 0= ⊥)
  (b:ℕ→ℕ→ℕ→ℚ)
  (hpay:∀i<I₀,Pricing (tray F A B d₀ w₀) i τ t c cut p Δ.card R₀ μ (b i))(H₀:ℕ):
  (∑n∈range H₀,(finrank Ω (U n):ℚ))≤bill (tray F A B d₀ w₀) τ t c cut I₀ R₀ b:=by
 have h:=graph.lift.fits law.free
 rw[hx,hy] at h
 obtain⟨L,T,den,num,g⟩:=rational_graph law graph.proportional h
 refine le_trans (sum_le_sum ?_) (charges_sum hpay H₀)
 intro n _
 exact g.level law l reg tag hc₀ ht hc he hY hi hprice hμ (hU n) (hon n) hend b hpay
end
end
end Iris71.Geo.Radial.Sextic
end
noncomputable section
namespace Iris71.Geo.Radial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
open Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable{P:Ideal R}{d:ℕ}{F Q J D N:R}{G:Root F}
variable{g:Decoders}{s:K}{t Γ:Finset K}{h:ℕ}
variable{H:Raw}
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
/-- Add the first label derivative to the exceptional equation, so that
removing the plane costs only two pole powers at every other point. -/
theorem sextic_nonsmooth_bound(q:PlaneLaw P F d)(p:InGraph P F H)(h:TwoLight P)
  (l:Law F (jetH H) (topH H) (botH H) G)
  (hx:planeX F=6)(hy:planeY F=1)
  (ha:0<planeA F)(ha':planeA F≤11000):
  ∃f:MvPolynomial (Fin 2) Ω,f≠0 ∧
   degreeOf 0 f≤8*(planeA F+p7000*planeB F)∧degreeOf 1 f≤43 ∧
   ∀z:Fin 5→Ω,z 4=z 3^p7000→aeval z F=0→aeval z (jetH H)=0 →
    ¬Smooth F (jetH H) (botH H) z→f∈thick ![z 3,z 0] 1:=by
 have hn:pderiv 3 F≠0:=by
  apply pderiv_ne_zero_of_natCast_ne_zero
  change (planeA F:Ω)≠0
  rw[Ne,CharP.cast_eq_zero_iff Ω p7000]
  exact fun hz=>(show planeA F<p7000 by unfold p7000;omega).not_ge (Nat.le_of_dvd ha hz)
 have hp:¬ F∣exceptionEq F (topH H) (botH H)*pderiv 3 F:=by
  intro hh
  have:=(l.prime.dvd_or_dvd hh).resolve_left (exception_proper q p h l)
  exact(partial_smaller hn).not_ge (totalDegree_le_of_dvd_of_isDomain this hn)
 have he:=freeW_mul l.exception_free (deriv_free l.free 3)
 have hd:=l.exception_dims.mul ((dims_plane l.free).partial 3)
 rw[hx,hy] at hd
 obtain⟨f,hf,hb,ho⟩:=meet_polynomial l.prime l.free l.balance.positive l.balance.ordered
  he hp hd (by decide)
 have h₁:degreeOf 1 f≤8*planeA F:=(hb 1).trans_eq (by
  simp[widths,hy];ring)
 have h₂:degreeOf 2 f≤8*planeB F:=(hb 2).trans_eq (by
  simp[widths,hy];ring)
 obtain⟨h₀,hh,hy'⟩:=collapse_bounds hf (h₁.trans_lt (show 8*planeA F<p7000 by unfold p7000;omega))
 refine⟨_,h₀,hh.trans ?_,hy'.trans ((hb 0).trans_eq ?_),?_⟩
 · exact(Nat.add_le_add h₁ (Nat.mul_le_mul_left _ h₂)).trans_eq (by ring)
 · simp[widths,hx,hy]
 intro z hz hx' hj he'
 apply collapse_order hz (ho z hx' ?_)
 rw[map_mul]
 by_cases hreg:Regular F (jetH H) (botH H) z
 · exact mul_eq_zero_of_right _ (by by_contra hs;exact he' ⟨hreg,hs⟩)
 exact mul_eq_zero_of_left (exception_zero p l hx' hj hreg) _
theorem sextic_nonsmooth_price{μ:ℚ}(price:PointPrice (pair g s) t μ)
  (hμ:0≤μ)(hr:μ*43≤1/100)
  (hs:Γ⊆t)(q:PlaneLaw P F d)(p:InGraph P F H)
  (l:Law F (jetH H) (topH H) (botH H) G)(light:TwoLight P)
  (on₀:On g s P Γ)(nz:∀z∈Γ, ¬Smooth F (jetH H) (botH H) (point g s z))
  (hx:planeX F=6)(hy:planeY F=1)
  (ha:0<planeA F)(ha':planeA F≤11000)(hb:0<planeB F):
  (Γ.card:ℚ)≤5000*p7000*planeB F:=by
 obtain⟨f,hf,he,hd,hz⟩:=sextic_nonsmooth_bound q p light l hx hy ha ha'
 have hc:=repeat_bound (d:=43) (m:=1) (e:=8*(planeA F+p7000*planeB F))
  (u:=1/100) (pair_injective g s).injOn (restrict_price price hs) hμ (by decide) (by norm_num)
  (by simpa using hr) hf he hd
  (fun z he=>hz _ (seeds_eq g s z) (on₀ z he F q.mem) (on₀ z he (jetH H) p.graph.law) (nz z he))
 have hu:cost (1/100)≤9:=by norm_num[cost]
 have hk:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu (show(0:ℚ)≤43 by norm_num))
  (show(0:ℚ)≤8*((planeA F:ℚ)+p7000*planeB F) by positivity)
 have ha₁:(planeA F:ℚ)≤11000:=by exact_mod_cast ha'
 have hb₁:1≤(planeB F:ℚ):=by exact_mod_cast hb
 push_cast at hc
 norm_num[p7000] at hk hc ⊢
 linarith only[hk,hc,ha₁,hb₁]
end Iris71.Geo.Radial
end
noncomputable section
namespace Iris71.Geo.Radial.Sextic
set_option backward.isDefEq.respectTransparency false
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:Decoders}{s:K}{Γ:Finset K}
variable{d A B τ t c d₀ w₀ cut R₀ I₀ M:ℕ}{μ:ℚ}
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
/-- A rank surplus excludes any system with at least M regular labels. The
exceptional labels pay a separate term linear in the second tag degree. -/
theorem bound(l:PlaneLaw P F d)(graph:InGraph P F H)(light:TwoLight P)
  (hx:planeX F=6)(hy:planeY F=1)(ha:0<planeA F)
  (ha':planeA F≤11000)(hb:0<planeB F)(on₀:On g s P Γ)
  (hprice:PointPrice (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*43≤1/100)
  (hc₀:0<c)(ht:t≤c)(hc:c≤τ)
  (U:ℕ→ System)(hU:∀n,U n≤bin (tray F A B d₀ w₀) 0 0)
  (hon:∀n, ∀v∈U n, ∀z∈Γ,WOrd (jetWeights τ t c) (point g s z) v (n+1))
  (hend:bin (tray F A B d₀ w₀) I₀ 0= ⊥)(b:ℕ→ℕ→ℕ→ℚ)
  (hpay:∀i<I₀,Pricing (tray F A B d₀ w₀) i τ t c cut p7000 M R₀ μ (b i))(H₀:ℕ)
  (hsurplus:bill (tray F A B d₀ w₀) τ t c cut I₀ R₀ b < ∑n∈range H₀,(finrank Ω (U n):ℚ)):
  Γ.card<M+5000*p7000*planeB F:=by
 obtain⟨G,law⟩:=make_law l graph (by omega)
 letI:Fact (Irreducible (plane F)):=⟨law.irred⟩
 let ok (z:K):=Smooth F (jetH H) (botH H) (point g s z)
 let good:=Γ.filter ok
 let bad:=Γ.filter fun z=> ¬ok z
 have hbad':=sextic_nonsmooth_price hprice hμ hr (show bad⊆Γ from filter_subset _ _) l graph
  law light (fun z hz=>on₀ z (mem_filter.mp hz).1) (fun z hz=>(mem_filter.mp hz).2) hx hy ha ha' hb
 have hbad:bad.card≤5000*p7000*planeB F:=by exact_mod_cast hbad'
 have hcount:good.card+bad.card=Γ.card:=card_filter_add_card_filter_not ok
 by_contra! hh
 obtain⟨Δ,hsub,hcard⟩:=exists_subset_card_eq (show M≤good.card by omega)
 have hΓ:Δ⊆Γ:=hsub.trans (filter_subset _ _)
 have hok (z:K) (hz:z∈Δ):Smooth F (jetH H) (botH H) (point g s z):=
  (mem_filter.mp (hsub hz)).2
 apply hsurplus.not_ge
 exact total (Z₅:=point g s) (Y₂:=pair g s) (p:=p7000) law l graph hx hy
  (fun z hz=>(hok z hz).1) (fun z hz=>(hok z hz).2) hc₀ ht hc (fun z _=>seeds_eq g s z)
  (fun z _=>rfl) (pair_injective g s).injOn (restrict_price hprice hΓ) hμ U hU
  (fun n v hv z hz=>hon n v hv z (hΓ hz)) hend b (by rw[hcard];exact hpay) H₀
end Iris71.Geo.Radial.Sextic
end
end
section
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000
noncomputable section
namespace Atlas71.Physical.Mixed
set_option backward.isDefEq.respectTransparency false
open Atlas71.Multi Iris71.Geo Iris71.Geo.Radial Iris71.Geo.Radial.Sextic
open Koala7054.Columns Koala7000.Plucker
open Koala6971.Order2 (Source2)
open K1 (I K p)
open K1_14 (L)
open Koala73.Slices Koala73.Slices.Orbit
open Koala73.Geometry MvPolynomial Module Finset
open scoped Classical
variable{A B h i D₀ W₀ H₀ τ C₀ C₁:ℕ}{U:Submodule L Source2}{R₀:ℤ}
variable{g:Decoders}{w:K}{t:Finset K}
set_option maxHeartbeats 2300000
set_option maxRecDepth 19000
set_option maxHeartbeats 250000 in
private lemma coordinate_bound_six{F:R}{e:Vector5}(ha:0<A)(hb:0<B)
  (hc:e∈box slots D₀ W₀ ![A-1,B-1]):
  Sextic.allowed (Sextic.tray F A B D₀ W₀) 0 0 e:=by
 have ha':e 3≤A-1:=hc.2.2 0
 have hb':e 4≤B-1:=hc.2.2 1
 exact⟨hc.1,hc.2.1,lt_of_le_of_lt ha' (Nat.sub_lt ha Nat.one_pos),
  lt_of_le_of_lt hb' (Nat.sub_lt hb Nat.one_pos)⟩
set_option maxHeartbeats 250000 in
theorem bundle_box_six(F:R)(ha:0<A)(hb:0<B):
  bundle g w t A B D₀ W₀ τ C₀ C₁ i≤Sextic.bin (Sextic.tray F A B D₀ W₀) 0 0:=by
 apply le_trans (mixedSections_le D₀ W₀ slots ![A-1,B-1] (marks5 g w t) (jetWeights τ C₀ C₁) (i+1))
 apply restrictSupport_mono
 intro e he
 exact coordinate_bound_six (F:=F) ha hb he
end Atlas71.Physical.Mixed
end
noncomputable section
namespace Iris71.Geo.Radial.Sextic
set_option backward.isDefEq.respectTransparency false
section
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
section
variable{i j k τ t c cut p M m n R₀ d e:ℕ}{μ:ℚ}{q:Tray}
set_option maxHeartbeats 1350000
set_option maxRecDepth 17000
/-- One rank test for a fixed slice, independent of the remaining normal orders. -/
def PriceAt(μ:ℚ)(d e m M:ℕ)(pay:ℚ):Prop:=
 ∃u s:ℚ,0≤u∧u<1∧μ*((1-s^2)*d)≤u*m ∧
  JetVolume7111.Enhanced d e m s (cost u) M u∧ticket d e s≤pay
structure Table(q:Tray) (i τ c cut p M R₀:ℕ) (μ:ℚ) (b:ℕ→ℕ→ℚ):Prop where
 nonneg:∀j≤limit q i, ∀m<R₀,0≤b j m
 price:∀j k m:ℕ,j≤k→k≤limit q i→c*(k-j)<τ*(m+1) →
  let r:=q.sizes i k j
  r 1<p∧PriceAt μ (r 0) (r 1+p*r 2) (cut+m+1) M (if m<R₀ then b j m else 0)
lemma pricing_time(hc:0<c)(hu:0<τ)(hx:start i τ t cut≤n)
  (hj:j≤ min (limit q i) ((n-start i τ t cut)/c)):
  let k:=min (limit q i) ((n-start i τ t cut)/c)
  let m:=(n-(start i τ t cut+c*j))/τ
  start i τ t cut+c*j+τ*m≤n∧n<start i τ t cut+c*j+τ*(m+1) ∧
   c*(k-j)<τ*(m+1)∧t*i+c*j+τ*(cut+m+1-1)<n+1:=by
 intro k m
 have hk:c*k≤n-start i τ t cut:=by
  rw[mul_comm];exact(Nat.le_div_iff_mul_le hc).mp (min_le_right _ _)
 have hj':c*j≤c*k:=Nat.mul_le_mul_left _ hj
 have hm:τ*m≤n-(start i τ t cut+c*j):=Nat.mul_div_le _ _
 have hm':n-(start i τ t cut+c*j)<τ*(m+1):=by
  rw[mul_comm τ (m+1)];exact(Nat.div_lt_iff_lt_mul hu).mp (Nat.lt_succ_self _)
 rw[Nat.mul_sub,Nat.add_sub_cancel,Nat.mul_add τ cut m]
 unfold start at *
 omega
theorem Table.pricing{b:ℕ→ℕ→ℚ}(tab:Table q i τ c cut p7000 M R₀ μ b)
  (hc:0<c)(hu:0<τ)(hw:q.capW<p7000)(t:ℕ):
  Pricing q i τ t c cut p7000 M R₀ μ b:=by
 refine⟨tab.nonneg,?_⟩
 intro n hn
 let k:=min (limit q i) ((n-start i τ t cut)/c)
 let m:=fun j=>(n-(start i τ t cut+c*j))/τ
 have hk:k≤limit q i:=min_le_left _ _
 have hh (j:ℕ) (hj:j≤k):=pricing_time (q:=q) hc hu hn hj
 have hp (j:ℕ) (hj:j≤k):=tab.price j k (m j) hj hk (hh j hj).2.2.1
 have hprice (j:ℕ) (hj:j≤k):=(hp j hj).2
 unfold PriceAt at hprice
 choose! u s hs using hprice
 have hkd:k≤q.depth i:=hk.trans (min_le_left _ _)
 have hkw:2*k≤q.room i:=by unfold limit at hk;omega
 let row:Row q i τ t c (n+1) p7000 M μ:=
  ⟨k,fun j=>cut+m j+1,u,s,hkd,hkw,fun j hj=>factorial_ne
   (by unfold Tray.room at hkw;omega),fun j hj=>(hh j hj).2.2.2,
   fun j hj=>(hp j hj).1,fun _ _=>Nat.succ_pos _,fun j hj=>(hs j hj).1,
   fun j hj=>(hs j hj).2.1,fun j hj=>(hs j hj).2.2.1,fun j hj=>(hs j hj).2.2.2.1⟩
 refine⟨row,rfl,?_⟩
 unfold Row.pay charge residual
 refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hk))
  (fun j hj _=>course_nn (tab.nonneg j (Nat.le_of_lt_succ (mem_range.mp hj))) _ _ _))
 apply sum_le_sum
 intro j hj
 have hj':j≤k:=Nat.le_of_lt_succ (mem_range.mp hj)
 refine(hs j hj').2.2.2.2.trans ?_
 have hn':=tab.nonneg j (hj'.trans hk)
 split
 next h=>exact course_le hn' h (hh j hj').1 (hh j hj').2.1
 exact course_nn hn' _ _ _
end
section
variable{μ μ' u s v z x y:ℚ}{D E M d e m n p:ℕ}
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
/-- After the largest shift is reached a single zero-price test suffices
for the entire infinite tail. -/
private lemma continue_cut{a b L m n:ℚ}(ha:0≤a)(hL:0≤L)(hm:0< m)
  (hmn:m≤n)(hc:a+m*b<L*m^2):a+n*b<L*n^2:=by
 have hb:b<L*m:=by
  apply lt_of_mul_lt_mul_left _ hm.le
  linarith only[ha,hc]
 have ht:=mul_nonneg (sub_nonneg.mpr hmn) (sub_nonneg.mpr hb.le)
 have hn:=mul_nonneg (mul_nonneg hL (hm.le.trans hmn)) (sub_nonneg.mpr hmn)
 linarith only[ht,hn,hc]
structure Voucher(μ:ℚ) (D E m M:ℕ) (v u s z:ℚ):Prop where
 positive:0< m
 lo:0≤ s
 hi:s≤1
 start:0≤u
 stop:u<1
 cost_le:cost u≤z
 small:μ*((1-s^2)*D)≤u*m
 test:((D:ℚ)*E*(1-s)*(z+2*s)+m*((D:ℚ)+E)<(M:ℚ)*(m:ℚ)^2 ∨
  (D:ℚ)*E*(1-s)*(z+1127/1000*s)+3*m*((D:ℚ)+E)<(M:ℚ)*(m:ℚ)^2) ∨
  (u≤17/250∧0<s ∧
   (D:ℚ)*E*JetVolume7111.Third.factor s+3*m*((D:ℚ)+E)<(M:ℚ)*(m:ℚ)^2)
 pay:ticket D E s≤v
lemma Voucher.apply(a:Voucher μ D E m M v u s z)(hn:m≤n)(hd:d≤D)(he:e≤E)
  (h0:0≤μ')(hμ:μ'≤μ):PriceAt μ' d e n M v:=by
 have hμ₀:=h0.trans hμ
 have hx:=a.lo
 have hy:=a.hi
 have hu:=a.start
 have hw:0≤1-s:=sub_nonneg.mpr hy
 have hw':0≤1-s^2:=by nlinarith
 have hz:0≤cost u:=le_trans (by norm_num:(0:ℚ)≤89/10) (le_max_left _ _)
 have hz':=hz.trans a.cost_le
 have hn':(m:ℚ)≤n:=Nat.cast_le.mpr hn
 have hd':(d:ℚ)≤D:=Nat.cast_le.mpr hd
 have he':(e:ℚ)≤E:=Nat.cast_le.mpr he
 refine⟨u,s,hu,a.stop,?_,?_,?_⟩
 · refine le_trans ?_ (a.small.trans (mul_le_mul_of_nonneg_left hn' hu))
   gcongr
 · have:=a.cost_le
   rcases a.test with (old|sharp)|⟨hsmall,hpos,cut⟩
   · left
     left
     refine lt_of_le_of_lt ?_ (continue_cut (by positivity) (by positivity)
      (Nat.cast_pos.mpr a.positive) hn' old)
     gcongr
   · refine Or.inl (Or.inr ⟨le_max_left _ _,hx,hy,?_⟩)
     rw[mul_assoc (3:ℚ) (m:ℚ) _,mul_left_comm (3:ℚ) (m:ℚ) _] at sharp
     rw[mul_assoc (3:ℚ) (n:ℚ) _,mul_left_comm (3:ℚ) (n:ℚ) _]
     refine lt_of_le_of_lt ?_ (continue_cut (by positivity) (by positivity)
      (Nat.cast_pos.mpr a.positive) hn' sharp)
     gcongr
   · refine Or.inr ⟨hsmall,hpos,hy,?_⟩
     have hf:0≤JetVolume7111.Third.factor s:=mul_nonneg hw (by nlinarith [sq_nonneg s])
     rw[mul_assoc (3:ℚ) (m:ℚ) _,mul_left_comm (3:ℚ) (m:ℚ) _] at cut
     rw[mul_assoc (3:ℚ) (n:ℚ) _,mul_left_comm (3:ℚ) (n:ℚ) _]
     refine lt_of_le_of_lt ?_ (continue_cut (by positivity) (by positivity)
      (Nat.cast_pos.mpr a.positive) hn' cut)
     gcongr
 · apply le_trans _ a.pay
   unfold ticket
   split
   · exact le_rfl
   gcongr
end
section
variable{D T m M p h l q K:ℕ}
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
def rate(p h:ℕ):ℚ:=((10002+nai4 h:ℚ)*1000)/(129*p)
def units(D T l:ℕ):ℕ:=
 if l=0 then 0 else D*T*l*l+(T+1)*1024^2
/-- The angular parameters are on lattices of denominators 1024 and 10000.
The price checks are natural-number inequalities throughout. -/
structure Stamp(D T m M p h l q K:ℕ):Prop where
 positive:0< m
 power:D<p
 angle:l≤1024
 distance:q<10000
 floor:8900≤K
 ceil:10000*(4000*10000+4001*(10000-q))≤K*(10000-q)^2
 small:(10002+nai4 h)*1000*D*(1024^2-l^2)*10000≤q*129*p*m*1024^2
 test:(D*T*(1024-l)*(K*1024+2000*l)+(T+1)*m*1000*1024^2<M*m*m*1000*1024^2 ∨
  D*T*(1024-l)*(K*1024+1127*l)+(T+1)*m*3000*1024^2<M*m*m*1000*1024^2) ∨
  (q≤680∧0<l ∧
   D*T*(1024-l)*(8900*1024^2+1000*l^2)+3*((T+1)*m*1000*1024^2)*1024 <
    M*m*m*1000*1024^2*1024+D*T*(1024-l)*(5200*l*1024))
lemma Stamp.cost_le(a:Stamp D T m M p h l q K):
  cost (q/10000)≤(K:ℚ)/1000:=by
 have hd:(q:ℚ)<10000:=by exact_mod_cast a.distance
 have hf:(8900:ℚ)≤K:=by exact_mod_cast a.floor
 have hc:=Nat.cast_le (α:=ℚ) |>.mpr a.ceil
 push_cast [Nat.cast_sub a.distance.le] at hc
 have hh:0<1-(q:ℚ)/10000:=by linarith
 unfold cost
 refine max_le (by linarith) ?_
 field_simp
 linarith only[hc]
lemma Stamp.smallness(a:Stamp D T m M p h l q K):
  rate p h*((1-((l:ℚ)/1024)^2)*D)≤(q:ℚ)/10000*m:=by
 have hp:=Nat.cast_pos (α:=ℚ) |>.mpr (Nat.zero_lt_of_lt a.power)
 have hh:=Nat.cast_le (α:=ℚ) |>.mpr a.small
 have hs:l^2≤1048576:=Nat.pow_le_pow_left a.angle 2
 push_cast [Nat.cast_sub hs] at hh
 unfold rate
 field_simp
 linarith only[hh]
lemma Stamp.voucher(a:Stamp D T m M p h l q K):
  Voucher (rate p h) D (p*T) m (p*M) ((p:ℚ)*units D T l/1024^2) (q/10000) (l/1024) (K/1000):=by
 have hd:(q:ℚ)<10000:=by exact_mod_cast a.distance
 have hD:(D:ℚ)+1≤p:=by exact_mod_cast a.power
 have hl:(l:ℚ)≤1024:=by exact_mod_cast a.angle
 refine⟨a.positive,by positivity,by linarith,by positivity,by linarith,a.cost_le,a.smallness,?_,?_⟩
 · have hp:=Nat.cast_pos (α:=ℚ) |>.mpr (Nat.zero_lt_of_lt a.power)
   have h₂:=mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg (α:=ℚ) m)
   rcases a.test with (ht|ht)|⟨hu,hs,ht⟩
   · left
     left
     have hh:=Nat.cast_lt (α:=ℚ) |>.mpr ht
     push_cast [Nat.cast_sub a.angle] at hh
     have h₁:=mul_lt_mul_of_pos_left hh hp
     push_cast
     linarith only[h₁,h₂]
   · left
     right
     have hh:=Nat.cast_lt (α:=ℚ) |>.mpr ht
     push_cast [Nat.cast_sub a.angle] at hh
     have h₁:=mul_lt_mul_of_pos_left hh hp
     push_cast
     linarith only[h₁,h₂]
   · have hq:(q:ℚ)≤680:=by exact_mod_cast hu
     have hs':(0:ℚ)<l:=by exact_mod_cast hs
     refine Or.inr ⟨by linarith,by positivity,?_⟩
     have hh:=Nat.cast_lt (α:=ℚ) |>.mpr ht
     push_cast [Nat.cast_sub a.angle] at hh
     have h₁:=mul_lt_mul_of_pos_left hh hp
     unfold JetVolume7111.Third.factor
     push_cast
     linarith only[h₁,h₂]
 · unfold ticket units
   by_cases h:l=0
   · simp[h]
   simp only[div_eq_zero_iff,Nat.cast_eq_zero,h,false_or,OfNat.ofNat_ne_zero,ite_false]
   push_cast
   linarith only[hD]
end
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000
section
variable{i j i₀ j₀ k m τ c c₀ τ₀ p lo hi δ b g:ℕ}{q:Tray}
/-- Maximal shift in a rectangle whose normal level is at most m.
The right endpoint is open, which saves one at exact quotients. -/
def shift(τ₀ c₀ m:ℕ):=(τ₀*(m+1)-1)/c₀
def reach(q:Tray)(i j δ:ℕ):=
 width (q.depth i) (q.room i) j (min (limit q i-j) δ)
def tagCap(B lo hi i g:ℕ):=
 B+hi*(g-i)-lo*(i-g)
def jetCap(q:Tray)(i j δ:ℕ):=q.depth i-j+5*reach q i j δ
theorem shift_le(hratio:τ*c₀≤τ₀*c)(hc:0<c)(h₀:0<c₀)
  (ht:c*(k-j)<τ*(m+1)):k-j≤ shift τ₀ c₀ m:=by
 unfold shift
 apply(Nat.le_div_iff_mul_le h₀).mpr
 have hx:=Nat.mul_lt_mul_of_pos_right ht h₀
 have hy:=Nat.mul_le_mul_right (m+1) hratio
 have hz:(k-j)*c₀<τ₀*(m+1):=by
  apply lt_of_mul_lt_mul_left _ hc.le
  linarith only[hx,hy]
 omega
theorem tag_le{B:ℕ}(hl:lo≤b)(hu:b≤hi)(hi₀:i₀≤ i)
  (hB:b*i<B)(hg:g≤δ):
  B-b*i-1+b*g+1≤tagCap B lo hi i₀ δ:=by
 have h₁:=Nat.mul_le_mul_left b hi₀
 have h₂:=Nat.mul_le_mul_left b hg
 have hB':B-b*i-1+(b*i+1)=B:=by
  rw[Nat.sub_sub,Nat.sub_add_cancel hB]
 unfold tagCap
 by_cases h:i₀≤δ
 · have hh:=Nat.mul_le_mul_right (δ-i₀) hu
   rw[Nat.mul_sub] at hh
   rw[Nat.sub_eq_zero_of_le h,mul_zero]
   omega
 · have hh:=Nat.mul_le_mul_right (i₀-δ) hl
   have hx:=Nat.mul_le_mul_left b (by omega:δ≤ i₀)
   rw[Nat.mul_sub b] at hh
   rw[Nat.sub_eq_zero_of_le (by omega:δ≤ i₀),mul_zero,add_zero]
   apply Nat.le_sub_of_add_le
   omega
private lemma subtract_le{a b c d:ℕ}(h:a≤b)(k:c≤d):a-d≤b-c:=by omega
theorem sizes_le(hl:lo≤q.b)(hu:q.b≤hi)
  (ha:0<q.A)(ha':q.A+q.a*(q.capW+q.capW/2)≤p)(hb:q.b*i<q.B)
  (hi₀:i₀≤ i)(hj₀:j₀≤j)(hk:k≤limit q i)(hδ:k-j≤δ):
  let r:=q.sizes i k j
  r 1<p∧r 0≤jetCap q i₀ j₀ δ∧r 1+p*r 2≤p*tagCap q.B lo hi i₀ (reach q i₀ j₀ δ):=by
 have hw:q.room i≤q.room i₀:=
  Nat.sub_le_sub_left (Nat.mul_le_mul_left q.y hi₀) q.capW
 have hd:q.depth i≤q.depth i₀:=
  Nat.sub_le_sub_left (Nat.mul_le_mul_left q.x hi₀) q.capD
 let g:=width (q.depth i) (q.room i) j (k-j)
 have hlim:limit q i≤limit q i₀:=min_le_min hd (Nat.div_le_div_right hw)
 have hk':k≤limit q i₀:=hk.trans hlim
 have hle:k-j≤ min (limit q i₀-j₀) δ:=le_min (subtract_le hk' hj₀) hδ
 have hg:g≤reach q i₀ j₀ δ:=by
  unfold g reach width
  exact min_le_min
   (Nat.add_le_add (subtract_le hw (Nat.mul_le_mul_left _ hj₀)) (subtract_le hle hj₀))
   (Nat.add_le_add (subtract_le hd hj₀) (Nat.mul_le_mul_left _ hle))
 have hg':g≤q.capW+q.capW/2:=by
  have hw':q.room i≤q.capW:=Nat.sub_le _ _
  have hk'':k≤q.capW/2:=(le_trans hk (min_le_right _ _)).trans (Nat.div_le_div_right hw')
  exact le_trans (min_le_left _ _) (Nat.add_le_add ((Nat.sub_le _ _).trans hw')
   ((Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans hk'')))
 have hc:=Nat.mul_le_mul_left q.a hg'
 have ht:=tag_le hl hu hi₀ hb hg
 have hr:q.left i+q.a*g<p:=by unfold Tray.left;omega
 change q.left i+q.a*g<p∧q.depth i-j+5*g≤jetCap q i₀ j₀ δ ∧
  q.left i+q.a*g+p*(q.right i+q.b*g)≤_
 refine⟨hr,?_,?_⟩
 · exact Nat.add_le_add (subtract_le hd hj₀) (Nat.mul_le_mul_left _ hg)
 refine le_trans ?_ (Nat.mul_le_mul_left p ht)
 rw[Nat.mul_succ]
 unfold Tray.right
 omega
end
section
variable{i j m n τ c c₀ τ₀ p lo hi δ cut M R₀ h:ℕ}{q:Tray}{μ:ℚ}
def quoteUnits(p x:ℕ):ℚ:=(p:ℚ)*x/1024^2
/-- A test at the bottom left corner of one cell, with any safe upper
bound on the vertical displacement. The zero-angle continuation can cover
all remaining normal orders. -/
def Covers(q:Tray)(lo hi τ₀ c₀ cut p M h i j m v:ℕ):Prop:=
 ∃i₀ j₀ m₀ δ l u K:ℕ,i₀≤ i∧j₀≤j∧m₀≤ m ∧
  (shift τ₀ c₀ m≤δ∨limit q i₀-j₀≤δ) ∧
  let d:=jetCap q i₀ j₀ δ
  let e:=tagCap q.B lo hi i₀ (reach q i₀ j₀ δ)
  Stamp d e (cut+m₀+1) M p h l u K∧units d e l≤v
theorem of_cells(hl:lo≤q.b)(hu:q.b≤hi)
  (ha:0<q.A)(ha':q.A+q.a*(q.capW+q.capW/2)≤p)(hb:q.b*i<q.B)
  (hc₀:0<c₀)(hc:0<c)(ht:τ*c₀≤τ₀*c)
  (hm:0≤μ)(hr:μ≤rate p h)(b:ℕ→ℕ→ℕ)
  (hcell:∀j≤limit q i, ∀m,Covers q lo hi τ₀ c₀ cut p M h i j m
   (if m<R₀ then b j m else 0)):
  Table q i τ c cut p (p*M) R₀ μ (fun j m=>quoteUnits p (b j m)):=by
 refine⟨fun _ _ _ _=>by unfold quoteUnits;positivity,?_⟩
 intro j k m hj hk hcost
 obtain⟨i₀,j₀,m₀,δ,l,u,K,hi₀,hj₀,hm₀,hδ,a,hv⟩:=hcell j (hj.trans hk) m
 have hs:k-j≤δ:=by
  rcases hδ with hδ|hδ
  · exact(shift_le ht hc hc₀ hcost).trans hδ
  · have hd:q.depth i≤q.depth i₀:=
     Nat.sub_le_sub_left (Nat.mul_le_mul_left q.x hi₀) q.capD
    have hw:q.room i≤q.room i₀:=
     Nat.sub_le_sub_left (Nat.mul_le_mul_left q.y hi₀) q.capW
    have hx:limit q i≤limit q i₀:=min_le_min hd (Nat.div_le_div_right hw)
    omega
 obtain⟨hA,hD,hE⟩:=sizes_le hl hu ha ha' hb hi₀ hj₀ hk hs
 refine⟨hA,?_⟩
 obtain⟨u',s',hu',hl',ha'',hc',hpay⟩:=
  a.voucher.apply (Nat.succ_le_succ (Nat.add_le_add_left hm₀ cut)) hD hE hm hr
 refine⟨u',s',hu',hl',ha'',hc',hpay.trans ?_⟩
 have h₁:=Nat.cast_le (α:=ℚ) |>.mpr hv
 have h₂:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg p))
  (by norm_num:(0:ℚ)≤1024^2)
 by_cases hh:m<R₀
 · simpa[hh,quoteUnits] using h₂
 simpa[hh] using h₂
end
end
end
section
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical
variable{q:Tray}{i j p I₀ R₀ τ t c cut:ℕ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
def boxSix(q:Tray)(i j:ℕ):=
 jets6 (q.capD+1-q.x*i-j) (q.capW+1-q.y*i-2*j)*(q.A-q.a*i)*(q.B-q.b*i)
def driftSix(q:Tray)(I₀:ℕ):= ∑i∈range I₀,boxSix q (i+1) 0
def tailSix(q:Tray):= ∑j∈range (limit q 0),boxSix q 0 (j+1)
def sumUnits(q:Tray)(I₀ R₀:ℕ)(b:ℕ→ℕ→ℕ→ℕ):=
 ∑i∈range I₀, ∑j∈range (limit q i+1), ∑m∈range R₀,b i j m
def spending(q:Tray)(τ t c cut p I₀ R₀:ℕ)(b:ℕ→ℕ→ℕ→ℕ):=
 1024^2*(t*driftSix q I₀+τ*cut*boxSix q 0 0+c*tailSix q)+6*τ*p*sumUnits q I₀ R₀ b
lemma box_eq(q:Tray)(i j:ℕ):(boxSix q i j:ℚ)=6*rankBox q i j:=by
 unfold boxSix rankBox
 rw[←bin_six];push_cast;rfl
lemma charge_eq(b:ℕ→ℕ→ℕ→ℕ)(q:Tray)(I₀ R₀ p:ℕ):
  (p:ℚ)*sumUnits q I₀ R₀ b =
   1024^2 * ∑i∈range I₀,volume q i R₀ (fun j m=>quoteUnits p (b i j m)):=by
 unfold sumUnits volume quoteUnits
 push_cast
 simp only[Finset.mul_sum]
 refine sum_congr rfl fun i _=>sum_congr rfl fun j _=>sum_congr rfl fun m _=> ?_
 ring
lemma spending_eq(b:ℕ→ℕ→ℕ→ℕ)(q:Tray)(τ t c cut p I₀ R₀:ℕ):
  (spending q τ t c cut p I₀ R₀ b:ℚ) =
  6*1024^2*bill q τ t c cut I₀ R₀ (fun i j m=>quoteUnits p (b i j m)):=by
 have h₁:(driftSix q I₀:ℚ)=6*∑i∈range I₀,rankBox q (i+1) 0:=by
  unfold driftSix
  simp only[Nat.cast_sum,box_eq,mul_sum]
 have h₂:(tailSix q:ℚ)=6*∑j∈range (limit q 0),rankBox q 0 (j+1):=by
  unfold tailSix
  simp only[Nat.cast_sum,box_eq,mul_sum]
 unfold spending bill
 push_cast
 rw[h₁,h₂,box_eq]
 linear_combination 6*(τ:ℚ)*charge_eq b q I₀ R₀ p
lemma surplus{R:ℤ}{b:ℕ→ℕ→ℕ→ℕ}
  (h:36*(spending q τ t c cut p I₀ R₀ b:ℤ)<6*1024^2*R):
  36*bill q τ t c cut I₀ R₀ (fun i j m=>quoteUnits p (b i j m))<(R:ℚ):=by
 have hh:36*(spending q τ t c cut p I₀ R₀ b:ℚ)<6*1024^2*(R:ℚ):=by exact_mod_cast h
 rw[spending_eq] at hh
 linarith only[hh]
end
section
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:Decoders}{s:K}{Γ:Finset K}
variable{d A B τ h c d₀ w₀ cut R₀ I₀ M S J:ℕ}{μ:ℚ}
variable{r:I→K}{B₀ V:Polynomial K}{f:Decoders}{a:ℕ}
variable{τ₀ c₀ lo hi top fee:ℕ}
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
structure Receipt(q:Tray) (τ t c S J h cut I₀ R₀ M τ₀ c₀ lo hi top fee:ℕ)
  (b:ℕ→ℕ→ℕ→ℕ):Prop where
 tag:0<q.A
 span:0<q.B
 char:q.capW<p7000
 budget:q.A+q.a*(q.capW+q.capW/2)≤p7000
 low:lo≤q.b
 high:q.b≤hi
 active:∀i<I₀,q.b*i<q.B
 endBox:q.capD<6*I₀∨q.capW<I₀∨q.A≤q.a*I₀∨q.B≤q.b*I₀
 steps:0<c₀
 motion:0<c
 ceiling:τ*c₀≤τ₀*c
 cost:p7000*M+5000*p7000*q.b≤fee*100000000000000
 cover:∀i<I₀, ∀j≤limit q i, ∀m,Covers q lo hi τ₀ c₀ cut p7000 M top i j m
  (if m<R₀ then b i j m else 0)
 surplus:36*(spending q τ t c cut p7000 I₀ R₀ b:ℤ) <
  6*1024^2*income S q.capD q.capW J (q.A-1) (q.B-1) h
end
end Iris71.Geo.Radial.Sextic
end
noncomputable section
namespace Iris71.Geo.Radial.Sextic.Page
set_option backward.isDefEq.respectTransparency false
section
set_option maxHeartbeats 1650000
set_option maxRecDepth 16000
section
open Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry ProximityPrize.Benchmark
open scoped Classical
variable{a:Page}{q:Tray}{D T m l i j i₀ j₀ n δ:ℕ}
theorem divUp_mul(x y:ℕ)(hy:0<y):x≤divUp x y*y:=by
 unfold divUp
 have h:=(Nat.div_lt_iff_lt_mul hy).mp (Nat.lt_succ_self ((x+y-1)/y))
 rw[Nat.succ_mul] at h
 omega
theorem stamp_ok(hm:0< m)(ht:a.stampTest D T m l=true):
  ∃q K:ℕ,Stamp D T m a.M p7000 a.top l q K:=by
 let q:=divUp ((10002+nai4 a.top)*1000*D*(1024^2-l^2)*10000) (129*2130706433*m*1024^2)
 let y:=10000-q
 let K:=max 8900 (divUp (10000*(4000*10000+4001*y)) (y^2))
 simp only[stampTest,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ht
 obtain⟨⟨⟨hd,hl⟩,hq⟩,ht⟩:=ht
 refine⟨q,K,hm,hd,hl,hq,le_max_left _ _,?_,?_,?_⟩
 · have hy:0<y:=Nat.sub_pos_of_lt hq
   exact le_trans (divUp_mul _ (y^2) (by positivity)) (Nat.mul_le_mul_right _ (le_max_right _ _))
 · have hx:=divUp_mul ((10002+nai4 a.top)*1000*D*(1024^2-l^2)*10000)
    (129*2130706433*m*1024^2) (by positivity)
   change _≤q*129*2130706433*m*1024^2
   simpa only[q,mul_assoc] using hx
 · rcases ht with (h|h)|h
   · exact Or.inl (Or.inl h)
   · left
     right
     change D*T*(1024-l)*(K*1024+1127*l)+3*((T+1)*m*1000*1024^2)<a.M*m*m*1000*1024^2 at h
     linarith only[h]
   · exact Or.inr h
structure Matches(a:Page) (q:Tray):Prop where
 six:q.x=6
 linear:q.y=1
 total:q.capD=a.D
 room:q.capW=a.W
 tags:q.B=a.B
def cap(a:Page)(i:ℕ):=min (a.D-6*i) ((a.W-i)/2)
theorem Matches.max(h:a.Matches q)(i:ℕ):limit q i=a.cap i:=by
 simp only[limit,cap,Tray.depth,Tray.room,h.six,h.linear,h.total,h.room,one_mul]
def paysAt(a:Page)(q:Tray)(i j n v:ℕ):=
 Covers q a.lo a.hi a.τ a.c a.cut p7000 a.M a.top i j n v
theorem slot_ok(h:a.Matches q)(hi:i₀≤ i)(hj:j₀≤j)(hm:m≤n)
  (hd:δ≤a.cap i₀-j₀)(hd':shift a.τ a.c n≤δ∨a.cap i₀-j₀≤δ)
  (ht:a.slot i₀ j₀ m δ l<reject):
  a.paysAt q i j n (a.slot i₀ j₀ m δ l):=by
 let x:=a.D-6*i₀-j₀
 let y:=a.W-i₀-2*j₀
 let g:=min (y+(δ-j₀)) (x+2*δ)
 let D:=x+5*g
 let T:=a.B+a.hi*(g-i₀)-a.lo*(i₀-g)
 have hx:reach q i₀ j₀ δ=g:=by
  simp only[reach,h.max,min_eq_right hd,width,Tray.room,Tray.depth,h.total,h.room,h.six,h.linear,one_mul]
  rfl
 have hy:jetCap q i₀ j₀ δ=D:=by rw[jetCap,hx,Tray.depth,h.total,h.six]
 have hz:tagCap q.B a.lo a.hi i₀ (reach q i₀ j₀ δ)=T:=by rw[hx,h.tags];rfl
 have ht':a.stampTest D T (a.cut+m+1) l=true:=by
  change (if a.stampTest D T (a.cut+m+1) l then units D T l else reject)<reject at ht
  split at ht
  · assumption
  exact False.elim ((lt_irrefl reject) ht)
 obtain⟨u,K,hs⟩:=stamp_ok (Nat.succ_pos _) ht'
 refine⟨i₀,j₀,m,δ,l,u,K,hi,hj,hm,by rw[h.max];exact hd',?_⟩
 dsimp only
 rw[hy,hz]
 refine⟨hs,?_⟩
 change units D T l≤ if a.stampTest D T (a.cut+m+1) l then units D T l else reject
 rw[ite_eq_left ht']
end
section
open Finset
open scoped Classical
variable{a:Page}{q:Tray}{i j i₀ j₀ m n u v:ℕ}
def length(a:Page):=144*a.step
def Paid(a:Page)(q:Tray)(i j m v:ℕ):Prop:=
 ∃b:ℕ→ℕ,(∑k∈range a.length,b k)≤v ∧
  ∀k,m≤k→a.paysAt q i j k (if k<a.length then b k else 0)
theorem paysAt.mono(h:a.paysAt q i j n u)(hu:u≤v):a.paysAt q i j n v:=by
 obtain⟨x,y,r,δ,l,z,K,hx,hy,hr,hδ,hz,hv⟩:=h
 exact⟨x,y,r,δ,l,z,K,hx,hy,hr,hδ,hz,hv.trans hu⟩
theorem Paid.extend(h:a.Paid q i j (m+a.step) v)(hm:m+a.step≤a.length)
  (hs:∀k,m≤k→k< m+a.step→a.paysAt q i j k u):
  a.Paid q i j m (a.step*u+v):=by
 obtain⟨b,hb,hd⟩:=h
 let r:=fun k=>if k∈Ico m (m+a.step) then u else 0
 refine⟨fun k=>r k+b k,?_,?_⟩
 · rw[sum_add_distrib]
   refine Nat.add_le_add ?_ hb
   unfold r
   rw[←sum_filter]
   have hx:(range a.length).filter (fun k=>k∈Ico m (m+a.step))=Ico m (m+a.step):=by
    ext k
    simp only[mem_filter,mem_range,mem_Ico]
    omega
   rw[hx,sum_const,Nat.card_Ico,smul_eq_mul,Nat.add_sub_cancel_left]
 intro k hk
 by_cases h:k< m+a.step
 · rw[ite_eq_left (h.trans_le hm)]
   apply(hs k hk h).mono
   dsimp only[r]
   rw[ite_eq_left (mem_Ico.mpr ⟨hk,h⟩)]
   omega
 refine(hd k (by omega)).mono ?_
 split
 · exact Nat.le_add_left _ _
 · exact le_rfl
theorem scan_ok(h:a.Matches q)(hi:i₀≤ i)(hj:j₀≤j)(ha:0<a.step)
  (f m z prior:ℕ)(hm:m+f*a.step≤a.length)
  (ht:a.scan i₀ j₀ f m z prior<reject):
  a.Paid q i j m (a.scan i₀ j₀ f m z prior):=by
 induction f generalizing m z prior with
 | zero=>rw[scan] at ht;exact False.elim ((lt_irrefl _) ht)
 | succ f ih=>
  let t:=a.cap i₀-j₀
  let δ:=min t ((a.τ*(m+a.step)-1)/a.c)
  rw[scan] at ht ⊢
  by_cases hz:z=1
  · simp only[hz,ite_true] at ht ⊢
    refine⟨fun _=>0,by simp,?_⟩
    intro k hk
    simp only[ite_self]
    have hy:=slot_ok h hi hj hk (le_rfl:t≤a.cap i₀-j₀) (Or.inr le_rfl) ht
    have he:a.slot i₀ j₀ m t 0=0:=by
     change a.slot i₀ j₀ m t 0<reject at ht
     simp only[slot,ite_true] at ht ⊢
     split at ht
     next hx=>simp only[hx,ite_true]
     exact False.elim ((lt_irrefl _) ht)
    rwa[he] at hy
  · simp only[hz,ite_false] at ht ⊢
    rw[Nat.succ_mul] at hm
    have hs:a.slot i₀ j₀ m δ (z%2048)<reject:=
     lt_of_le_of_lt (Nat.le_mul_of_pos_left _ ha) ((Nat.le_add_right _ _).trans_lt ht)
    refine Paid.extend (ih (m+a.step) (advance z prior) (z%2048) (by omega) ((Nat.le_add_left _ _).trans_lt ht))
     (by omega) ?_
    intro k hk hk'
    refine slot_ok h hi hj hk (min_le_left _ _) ?_ hs
    have hh:shift a.τ a.c k≤(a.τ*(m+a.step)-1)/a.c:=
     Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.mul_le_mul_left a.τ hk') _)
    unfold cap
    omega
end
end
section
open Finset
open scoped Classical
section
variable{a:Page}{q:Tray}{i j x m v:ℕ}
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
def least(a:Page)(q:Tray)(i j:ℕ):=
 sInf {v | a.Paid q i j 0 v∨reject≤v}
theorem least_paid(h:a.least q i j<reject):a.Paid q i j 0 (a.least q i j):=by
 have hne:{v | a.Paid q i j 0 v∨reject≤v}.Nonempty:=⟨reject,Or.inr le_rfl⟩
 exact(show a.Paid q i j 0 (a.least q i j)∨reject≤a.least q i j from
  Nat.sInf_mem hne).resolve_right h.not_ge
theorem least_le(h:a.Matches q)(ha:0<a.step)(hi:i≤x){y:ℕ}(hj:j≤y)(z:ℕ):
  a.least q x y≤a.scan i j 144 0 z 0:=by
 apply Nat.sInf_le
 by_cases hn:a.scan i j 144 0 z 0<reject
 · exact Or.inl (scan_ok h hi hj ha 144 0 z 0 (by unfold length;omega) hn)
 exact Or.inr (le_of_not_gt hn)
theorem take_part{n j r w u:ℕ}(f:ℕ→ℕ)(hn:n≤u)
  (h:∀y,j≤y→f y≤w):
  ∑y∈Ico j n,f y≤w*min r (u-j) + ∑y∈Ico (j+r) n,f y:=by
 by_cases hj:j≤n
 · let b:=min (j+r) n
   have hb:j≤b:=le_min (Nat.le_add_right _ _) hj
   have hc:b≤n:=min_le_right _ _
   rw[←sum_Ico_consecutive _ hb hc]
   apply Nat.add_le_add
   · calc
      _≤ ∑_∈Ico j b,w:=sum_le_sum fun _ hy=>h _ (mem_Ico.mp hy).1
      _=w*(b-j):=by rw[sum_const,Nat.card_Ico,smul_eq_mul,mul_comm]
      _≤_:=Nat.mul_le_mul_left w (by unfold b;omega)
   · by_cases ht:j+r≤n
     · simp[b,min_eq_left ht]
     simp[b,min_eq_right (le_of_not_ge ht)]
 · rw[Ico_eq_empty_of_le (by omega:n≤j),sum_empty]
   exact Nat.zero_le _
theorem cap_le(a:Page)(hi:i≤x):a.cap x≤a.cap i:=by
 unfold cap;omega
theorem row_ok(h:a.Matches q)(ha:0<a.step)(hi:i≤x)(w:List ℕ)(j:ℕ)
  (hr:a.row i j w<reject):
  (∑y∈Ico j (a.cap x+1),a.least q x y)*min a.di (a.stop-i)≤a.row i j w:=by
 induction w generalizing j with
 | nil=>
  rw[row] at hr ⊢
  split at hr
  next hh=>
   have hx:a.cap i<j:=hh
   rw[Ico_eq_empty_of_le (Nat.succ_le_of_lt ((cap_le a hi).trans_lt hx)),sum_empty,zero_mul]
   exact Nat.zero_le _
  exact False.elim ((lt_irrefl _) hr)
 | cons z zs ih=>
  rw[row] at hr ⊢
  have hh:=take_part (r:=a.dj) (a.least q x) (Nat.succ_le_succ (cap_le a hi))
   (fun y hy=>least_le h ha hi (j:=j) hy z)
  refine le_trans (Nat.mul_le_mul_right _ hh) ?_
  rw[Nat.add_mul]
  exact Nat.add_le_add (by unfold cap;apply le_of_eq;ring)
   (ih _ ((Nat.le_add_left _ _).trans_lt hr))
end
section
variable{a:Page}{q:Tray}{i j k u v:ℕ}
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
def line(a:Page)(q:Tray)(i:ℕ):= ∑y∈range (a.cap i+1),a.least q i y
theorem line_ok(h:a.Matches q)(ha:0<a.step)(w:List ℕ)(i:ℕ)
  (hr:a.row i 0 w<reject):
  ∑x∈Ico i (min a.stop (i+a.di)),a.line q x≤a.row i 0 w:=by
 let n:=min a.di (a.stop-i)
 have hn: #(Ico i (min a.stop (i+a.di)))=n:=by rw[Nat.card_Ico];unfold n;omega
 by_cases h₀:n=0
 · rw[card_eq_zero.mp (hn.trans h₀),sum_empty];exact Nat.zero_le _
 apply le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero h₀)
 rw[Finset.sum_mul]
 calc
  _≤ ∑_∈Ico i (min a.stop (i+a.di)),a.row i 0 w:=by
   apply sum_le_sum
   intro x hx
   have hh:=row_ok h ha (mem_Ico.mp hx).1 w 0 hr
   have he:Ico 0 (a.cap x+1)=range (a.cap x+1):=by ext;simp
   rw[he] at hh
   exact hh
  _=_:=by rw[sum_const,hn,smul_eq_mul,mul_comm]
theorem rows_ok(h:a.Matches q)(ha:0<a.step)(w:List (List ℕ))(i:ℕ)
  (hr:a.rows i w<reject):
  ∑x∈Ico i (min a.stop (i+a.di*w.length)),a.line q x≤a.rows i w:=by
 induction w generalizing i with
 | nil=>
  rw[List.length_nil,mul_zero,add_zero,Ico_eq_empty_of_le (min_le_right _ _),sum_empty]
  exact Nat.zero_le _
 | cons w ws ih=>
  rw[rows] at hr ⊢
  have h₁:=line_ok h ha w i ((Nat.le_add_right _ _).trans_lt hr)
  have h₂:=ih (i+a.di) ((Nat.le_add_left _ _).trans_lt hr)
  rw[List.length_cons,Nat.mul_succ,show i+(a.di*ws.length+a.di)=i+a.di+a.di*ws.length by omega]
  by_cases ht:i+a.di≤a.stop
  · rw[min_eq_right ht] at h₁
    rw[←sum_Ico_consecutive _ (Nat.le_add_right i a.di) (le_min ht (Nat.le_add_right _ _))]
    exact Nat.add_le_add h₁ h₂
  · rw[min_eq_left (by omega:a.stop≤ i+a.di+a.di*ws.length)]
    rw[min_eq_left (by omega:a.stop≤ i+a.di)] at h₁
    exact h₁.trans (Nat.le_add_right _ _)
def Audit(a:Page)(i j v:ℕ):Prop:=
 i≤j∧ ∀q,a.Matches q→ ∑x∈Ico i j,a.line q x≤v
theorem gather(w:List (List ℕ))
  (ht:a.rows i w≤v∧v<reject∧0<a.step∧i≤j∧j≤a.stop∧j≤ i+a.di*w.length):
  a.Audit i j v:=by
 obtain⟨h,hv,ha,hij,hj,hk⟩:=ht
 refine⟨hij,fun q hq=>le_trans ?_ ((rows_ok hq ha w i (h.trans_lt hv)).trans h)⟩
 apply sum_le_sum_of_subset
 intro x hx
 simp only[mem_Ico,lt_min_iff] at hx ⊢
 omega
theorem Audit.append(h:a.Audit i j u)(h':a.Audit j k v):a.Audit i k (u+v):=by
 refine⟨h.1.trans h'.1,fun q hq=> ?_⟩
 rw[←sum_Ico_consecutive _ h.1 h'.1]
 exact Nat.add_le_add (h.2 q hq) (h'.2 q hq)
theorem Stamped.audit(h:a.Stamped i j v):a.Audit i j v:=by
 induction h with
 | gather w ht=>exact Page.gather w ht
 | append _ _ hl hr=>exact hl.append hr
end
section
variable{a:Page}{q:Tray}{i j k u v I₀:ℕ}
set_option maxHeartbeats 1550000
set_option maxRecDepth 18000
theorem Audit.afford(h:a.Audit 0 a.stop v)(hv:v<reject)
  (hq:a.Matches q)(hi:I₀≤a.stop):
  ∃b:ℕ→ℕ→ℕ→ℕ,sumUnits q I₀ a.length b≤v ∧
   ∀i<I₀, ∀j≤limit q i, ∀m,a.paysAt q i j m (if m<a.length then b i j m else 0):=by
 have hh: ∑x∈range I₀,a.line q x≤v:=by
  refine le_trans ?_ (h.2 q hq)
  apply sum_le_sum_of_subset
  intro x hx
  exact mem_Ico.mpr ⟨Nat.zero_le _,(mem_range.mp hx).trans_le hi⟩
 have paid (i:ℕ) (hi:i<I₀) (j:ℕ) (hj:j≤limit q i):
   a.Paid q i j 0 (a.least q i j):=by
  rw[hq.max] at hj
  have hx:a.line q i≤ ∑x∈range I₀,a.line q x:=
   single_le_sum (fun _ _=>Nat.zero_le _) (mem_range.mpr hi)
  have hy:a.least q i j≤a.line q i:=
   single_le_sum (f:=a.least q i) (fun _ _=>Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hj))
  exact least_paid (hy.trans_lt (hx.trans_lt (hh.trans_lt hv)))
 unfold Paid at paid
 choose! b hb hc using paid
 refine⟨b,?_,fun i hi j hj m=>hc i hi j hj m (Nat.zero_le _)⟩
 apply le_trans _ hh
 apply sum_le_sum
 intro i hi
 unfold line
 rw[←hq.max]
 exact sum_le_sum fun j hj=>hb i (mem_range.mp hi) j (Nat.le_of_lt_succ (mem_range.mp hj))
open Atlas71.Physical.Mixed Atlas71.Physical ProximityPrize.Benchmark
variable{h J S τ c fee:ℕ}
structure Within(a:Page) (q:Tray) (τ c I₀ fee:ℕ):Prop where
 matchesTray:a.Matches q
 positive:0<q.A
 span:0<q.B
 char:q.capW<p7000
 budget:q.A+q.a*(q.capW+q.capW/2)≤p7000
 low:a.lo≤q.b
 high:q.b≤a.hi
 bound:I₀≤a.stop
 active:∀i<I₀,q.b*i<q.B
 endBox:q.capD<6*I₀∨q.capW<I₀∨q.A≤q.a*I₀∨q.B≤q.b*I₀
 steps:0<a.c
 motion:0<c
 ceiling:τ*a.c≤a.τ*c
 cost:p7000*a.M+5000*p7000*q.b≤fee*100000000000000
def totalSix(a:Page)(q:Tray)(τ t c I₀ v:ℕ):=
 1024^2*(t*driftSix q I₀+τ*a.cut*boxSix q 0 0+c*tailSix q)+6*τ*p7000*v
theorem Audit.receipt(ok:a.Audit 0 a.stop v)(hv:v<reject)(fit:a.Within q τ c I₀ fee)
  (hs:36*(a.totalSix q τ (2*h) c I₀ v:ℤ) <
   6*1024^2*Atlas71.Physical.Mixed.income S q.capD q.capW J (q.A-1) (q.B-1) h):
  ∃b,Receipt q τ (2*h) c S J h a.cut I₀ a.length a.M a.τ a.c a.lo a.hi a.top fee b:=by
 obtain⟨b,hb,hc⟩:=ok.afford hv fit.matchesTray fit.bound
 refine⟨b,fit.positive,fit.span,fit.char,fit.budget,fit.low,fit.high,fit.active,fit.endBox,
  fit.steps,fit.motion,fit.ceiling,fit.cost,hc,?_⟩
 have hh:spending q τ (2*h) c a.cut p7000 I₀ a.length b≤a.totalSix q τ (2*h) c I₀ v:=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ hb) _
 exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hh) (by decide)) hs
end
end
end Iris71.Geo.Radial.Sextic.Page
end
end
section
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000
open Iris71.Geo.Radial.Quintic (drift depthTail blocks_eq)
namespace Iris71.Geo.Radial.Sextic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Finset ProximityPrize.Benchmark Atlas71.Physical.Mixed.Numeric
open Atlas71.Physical
open scoped Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
structure Book where
 p:Page
 x:Stock
 J:ℕ
 A:ℕ
 al:ℕ
 ah:ℕ
 lo:ℕ
 simple:ℕ
 save:ℕ
 fee:ℕ
 F:ℕ
 tailCount:ℕ
 V:ℕ
namespace Book
def rail(r:Book)(b:ℕ):=min r.p.stop ((r.p.B-1)/b+1)
def panel(r:Book)(a b:ℕ):Tray:=⟨6,1,a,b,r.A,r.p.B,r.p.D,r.p.W⟩
def tangent(h m:ℕ):=47284+h-2*m
def breadth(r:Book)(h:ℕ):=3*(h-r.save)
def full(r:Book):=jets6 (r.p.D+1) (r.p.W+1)*r.A*r.p.B
def tail(r:Book):=r.tailCount*r.A*r.p.B
def margin(r:Book)(h:ℤ):ℤ:=
 let y:ℤ:=r.p.τ+h-r.lo
 let z:ℤ:=r.p.c+3*(h-r.lo)
 6*1024^2*r.x.bank r.J r.A r.p.B h -
  36*(1024^2*(2*h*r.F+y*r.p.cut*r.full+z*r.tail)+6*y*p7000*r.V)
def Ready(r:Book):Prop:=
 r.x.D=r.p.D∧r.x.W=r.p.W∧0<r.A∧0<r.p.B∧0<r.p.lo ∧
 r.p.W<p7000∧r.A+r.ah*(r.p.W+r.p.W/2)≤p7000 ∧
 (r.p.D<6*r.p.stop∨r.p.W<r.p.stop∨r.p.B≤r.p.lo*r.p.stop) ∧
 r.p.c=3*(r.lo-r.save)∧r.p.τ=47284+r.lo-2*r.simple ∧
 0<r.p.c∧r.p.c≤3*r.p.τ∧2*r.lo≤r.p.c ∧
 p7000*r.p.M+5000*p7000*r.p.hi≤r.fee*100000000000000 ∧
 970≤r.lo∧r.lo<r.p.top∧r.p.top≤5547∧r.simple≤r.lo ∧
 Mixed.altitude r.x.S r.p.D r.p.W r.p.top≤6*K1.p ∧
 2*r.J≤r.p.W∧r.p.W+2*r.J≤r.p.D∧2*r.x.S+8*r.J≤r.p.W+2*r.p.D ∧
 r.p.D*(131071+r.lo-2*r.lo)≤r.x.S*178295+r.p.W ∧
 r.V<Page.reject∧0<r.margin (max r.lo (if r.lo=1000 then 1257 else if r.lo=1468 then 1748 else 1165):ℕ)∧0<r.margin r.p.top∧(if r.lo=1000 then 1257 else if r.lo=1468 then 1748 else 1165)<r.p.top
instance (r:Book):Decidable r.Ready:=by unfold Ready;infer_instance
structure Checked(r:Book):Prop where
 stock:r.x.Verified
 audit:r.p.Audit 0 r.p.stop r.V
 drift:Quintic.drift r.p.D r.p.W r.A r.p.B 6 r.al r.p.lo r.p.stop=r.F
 tails:depthTail r.p.D r.p.W=r.tailCount
 ready:r.Ready
variable{r:Book}{a b h m:ℕ}
theorem interpolate(r:Book)(l t h:ℤ):
  (t-l)*r.margin h=(t-h)*r.margin l+(h-l)*r.margin t:=by
 unfold margin Stock.bank
 ring
theorem profit(ok:r.Checked)(low:r.lo≤h)(cut:(if r.lo=1000 then 1257 else if r.lo=1468 then 1748 else 1165)≤h)(high:h≤r.p.top):0<r.margin h:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hlt,_,_,_,_,_,_,_,_,h₀,h₁,htop⟩:=ok.ready
 have hl:((max r.lo (if r.lo=1000 then 1257 else if r.lo=1468 then 1748 else 1165):ℕ):ℤ)≤h:=by exact_mod_cast (max_le low cut)
 have ht:(h:ℤ)≤r.p.top:=by exact_mod_cast high
 have hl':((max r.lo (if r.lo=1000 then 1257 else if r.lo=1468 then 1748 else 1165):ℕ):ℤ)<r.p.top:=by omega
 have hm:=interpolate r (max r.lo (if r.lo=1000 then 1257 else if r.lo=1468 then 1748 else 1165):ℕ) r.p.top h
 have hh:0<((r.p.top:ℤ)-((max r.lo (if r.lo=1000 then 1257 else if r.lo=1468 then 1748 else 1165):ℕ):ℤ))*r.margin h:=by
  rw[hm]
  rcases lt_or_eq_of_le hl with h'|h'
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht) h₀.le) (mul_pos (sub_pos.mpr h') h₁)
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (h' ▸ hl')) h₀)
     (mul_nonneg (sub_nonneg.mpr hl) h₁.le)
 exact pos_of_mul_pos_right hh (sub_nonneg.mpr hl'.le)
theorem drift_le(ok:r.Checked)(ha:r.al≤a)(hb:r.p.lo≤b):
  driftSix (r.panel a b) (r.rail b)≤r.F:=by
 rw[←ok.drift,drift,blocks_eq]
 refine le_trans ?_ (sum_le_sum_of_subset (range_mono (min_le_left r.p.stop ((r.p.B-1)/b+1))))
 unfold driftSix
 apply sum_le_sum
 intro i _
 simp only[boxSix,panel,one_mul,Nat.sub_zero,mul_zero]
 exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ ha) _))
  (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hb) _)
theorem tail_eq(ok:r.Checked)(a b:ℕ):
  tailSix (r.panel a b)=r.tail:=by
 rw[tail,←ok.tails,depthTail,blocks_eq]
 simp only[tailSix,limit,Tray.depth,Tray.room,panel,boxSix,mul_zero,Nat.sub_zero,sum_mul]
end Book
end Iris71.Geo.Radial.Sextic
namespace Iris71.Geo.Radial.Sextic.Book
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Finset ProximityPrize.Benchmark Atlas71.Physical.Mixed.Numeric
open Atlas71.Physical
open scoped Classical
variable{r:Book}{a b h m:ℕ}
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
structure Window(r:Book) (a b h m:ℕ):Prop where
 low:r.lo≤h
 cutoff:(if r.lo=1000 then 1257 else if r.lo=1468 then 1748 else 1165)≤h
 high:h≤r.p.top
 simple:r.simple≤ m
 cap:m≤h
 tags:r.al≤a∧a≤r.ah∧r.p.lo≤b∧b≤r.p.hi
theorem fits(ok:r.Checked)(w:r.Window a b h m):Mixed.Fits r.x.S r.p.D r.p.W r.J h:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hlo,_,htop,_,hh,hw,hd,hsize,hbase,_⟩:=ok.ready
 have low:=w.low
 have high:=w.high
 refine⟨by omega,?_,hw,hd,hsize,?_,by omega⟩
 · apply le_trans _ hh
   unfold Mixed.altitude
   gcongr
 · exact le_trans (Nat.mul_le_mul_left _ (by omega)) hbase
theorem height(ok:r.Checked)(w:r.Window a b h m):
  2*h≤r.breadth h∧tangent h m≤r.p.τ+(h-r.lo)∧r.breadth h=r.p.c+3*(h-r.lo) ∧
  tangent h m*r.p.c≤r.p.τ*r.breadth h:=by
 obtain⟨_,_,_,_,_,_,_,_,hc,hτ,hc₀,hs,hc',_,_,_,_,hm,_⟩:=ok.ready
 have low:=w.low
 have hn:=w.simple
 have hy:tangent h m≤r.p.τ+(h-r.lo):=by unfold tangent;omega
 have hz:r.breadth h=r.p.c+3*(h-r.lo):=by unfold breadth;omega
 refine⟨by omega,hy,hz,?_⟩
 rw[hz]
 linarith only[Nat.mul_le_mul_right r.p.c hy,Nat.mul_le_mul_right (h-r.lo) hs]
theorem within(ok:r.Checked)(w:r.Window a b h m):
  r.p.Within (r.panel a b) (tangent h m) (r.breadth h) (r.rail b) r.fee:=by
 obtain⟨_,_,ha,hB,hlo,hw,hmax,hcap,_,_,hc,_,_,hfee,_⟩:=ok.ready
 obtain⟨_,ha',hb,hb'⟩:=w.tags
 have hp:0<b:=hlo.trans_le hb
 have hz:=height ok w
 refine⟨⟨rfl,rfl,rfl,rfl,rfl⟩,ha,hB,hw,?_,hb,hb',min_le_left _ _,?_,?_,hc,
  (by omega),hz.2.2.2,?_⟩
 · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ha') r.A) hmax
 · intro i hi
   change b*i<r.p.B
   have hu:i≤(r.p.B-1)/b:=by unfold rail at hi;omega
   rw[mul_comm]
   have:=(Nat.le_div_iff_mul_le hp).mp hu
   omega
 · simp only[panel]
   have hh:=Nat.mul_le_mul_right r.p.stop hb
   have he:r.p.B-1<((r.p.B-1)/b+1)*b:=
    (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
   rw[mul_comm _ b] at he
   unfold rail
   rcases le_total r.p.stop ((r.p.B-1)/b+1) with h|h
   · rw[min_eq_left h];omega
   · rw[min_eq_right h];omega
 · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left (5000*p7000) hb') (p7000*r.p.M)) hfee
end
section
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
theorem cash(ok:r.Checked)(w:r.Window a b h m):
  36*(r.p.totalSix (r.panel a b) (tangent h m) (2*h) (r.breadth h) (r.rail b) r.V:ℤ) <
   6*1024^2*Mixed.income r.x.S r.p.D r.p.W r.J (r.A-1) (r.p.B-1) h:=by
 obtain⟨hd,hw,ha,hB,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=ok.ready
 have hx:=profit ok w.low w.cutoff w.high
 have hs:=Stock.bank_le ok.stock r.J r.A r.p.B h ha hB (fits ok w).stop
 rw[hd,hw] at hs
 have hy:=height ok w
 have low:=w.low
 have hh:(r.p.totalSix (r.panel a b) (tangent h m) (2*h) (r.breadth h) (r.rail b) r.V:ℤ) ≤
   1024^2*(2*(h:ℤ)*r.F+(r.p.τ+h-(r.lo:ℤ))*r.p.cut*r.full+
    (r.p.c+3*((h:ℤ)-r.lo))*r.tail)+6*(r.p.τ+h-(r.lo:ℤ))*p7000*r.V:=by
  have h₁:(tangent h m:ℤ)≤r.p.τ+h-(r.lo:ℤ):=by omega
  have h₂:(r.breadth h:ℤ)=r.p.c+3*((h:ℤ)-r.lo):=by omega
  have h₃:=drift_le ok w.tags.1 w.tags.2.2.1
  have h₄:boxSix (r.panel a b) 0 0=r.full:=by simp[panel,boxSix,full]
  rw[Page.totalSix,h₄,tail_eq ok]
  push_cast
  rw[h₂]
  gcongr
 unfold margin at hx
 dsimp only at hx
 linarith only[hh,hx,hs]
theorem produce(ok:r.Checked)(w:r.Window a b h m):
  ∃f,Receipt (r.panel a b) (tangent h m) (2*h) (r.breadth h) r.x.S r.J h r.p.cut (r.rail b)
   r.p.length r.p.M r.p.τ r.p.c r.p.lo r.p.hi r.p.top r.fee f:=by
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hv,_⟩:=ok.ready
 exact ok.audit.receipt hv (within ok w) (cash ok w)
end
end Iris71.Geo.Radial.Sextic.Book
namespace Iris71.Geo.Radial.Sextic.Catalog
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
/-- A row of the price table, on an inclusive range of tags. -/
def Row(l t s k f A B x y:ℕ):Prop:=
 ∀a b,A≤a→a≤B→x≤b→ b≤y →
  ∃r:Book,r.Checked∧r.lo=l∧r.p.top=t∧r.simple=s∧r.save=k ∧
   r.fee=f∧r.al≤a∧a≤r.ah∧r.p.lo≤b∧b≤r.p.hi
theorem Row.single{r:Book}(ok:r.Checked):
  Row r.lo r.p.top r.simple r.save r.fee r.al r.ah r.p.lo r.p.hi:=
 fun _ _ ha ha' hb hb'=>⟨r,ok,rfl,rfl,rfl,rfl,rfl,ha,ha',hb,hb'⟩
variable{l t s k f A B x y:ℕ}
theorem Row.extend(m:ℕ)(u:Row l t s k f A B x m)(v:Row l t s k f A B (m+1) y):
  Row l t s k f A B x y:=by
 intro a b ha ha' hb hb'
 rcases le_or_gt b m with h|h
 · exact u a b ha ha' hb h
 · exact v a b ha ha' h hb'
def charge(a:ℕ):ℕ:=
 if a≤900 then 760 else if a≤3000 then 810 else if a≤6000 then 860 else 930
def Lane(l t s k:ℕ):Prop:=
 Row l t s k 760 1 900 1 24∧Row l t s k 810 901 3000 1 24 ∧
 Row l t s k 860 3001 6000 1 24∧Row l t s k 930 6001 11000 1 24
theorem Lane.find(u:Lane l t s k){a b:ℕ}
  (ha:0<a)(ha':a≤11000)(hb:0<b)(hb':b≤24):
  ∃r:Book,r.Checked∧r.lo=l∧r.p.top=t∧r.simple=s∧r.save=k ∧
   r.fee=charge a∧r.al≤a∧a≤r.ah∧r.p.lo≤b∧b≤r.p.hi:=by
 unfold charge
 split_ifs with r n q
 · exact u.1 a b ha r hb hb'
 · exact u.2.1 a b (by omega) n hb hb'
 · exact u.2.2.1 a b (by omega) q hb hb'
 · exact u.2.2.2 a b (by omega) ha' hb hb'
end Iris71.Geo.Radial.Sextic.Catalog
noncomputable section
namespace Iris71.Geo.Radial.Sextic
set_option backward.isDefEq.respectTransparency false
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:Decoders}{s:K}{Γ U₀:Finset K}
variable{d A B τ h c d₀ w₀ cut R₀ I₀ M S J:ℕ}{μ:ℚ}
variable{r:I→K}{B₀ V:Polynomial K}{f:Decoders}{a:ℕ}
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
section
/-- A single mixed lift and the diagonal rank inequality supply all weighted
sections needed by the two-variable estimate. -/
theorem count_subset(l:PlaneLaw P F d)(graph:InGraph P F H)(light:TwoLight P)
  (hx:planeX F=6)(hy:planeY F=1)(ha:0<planeA F)
  (ha':planeA F≤11000)(hb:0<planeB F)(on₀:On g s P Γ)
  (hprice:PointPrice (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*43≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178295≤(marks r (g z)).card)
  (he:(a+953≤B₀.natDegree∧1075≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)(hlift:HasMixedLift g s U₀ h τ c)
  (fit:Mixed.Fits S d₀ w₀ J h)(ht:2*h≤c)(hA:0<A)(hB:0<B)
  (hi:d₀<6*I₀∨w₀<I₀∨A≤planeA F*I₀∨B≤planeB F*I₀)
  (b:ℕ→ℕ→ℕ→ℚ)
  (hpay:∀i<I₀,Pricing (tray F A B d₀ w₀) i τ (2*h) c cut p7000 M R₀ μ (b i))
  (hsurplus:36*bill (tray F A B d₀ w₀) τ (2*h) c cut I₀ R₀ b <
   (income S d₀ w₀ J (A-1) (B-1) h:ℚ)):
  Γ.card<M+5000*p7000*planeB F:=by
 obtain⟨nh,U,u⟩:=obtain_mixed (A-1) (B-1) ch agree he hlift fit ht
 have hh:=fit.low
 refine bound l graph light hx hy ha ha' hb on₀ hprice hμ hr (by omega) ht u.cap
  (bundle g s U₀ A B d₀ w₀ τ (2*h) c) (fun _=>bundle_box_six F hA hB)
  (fun _ _ hv _ hz=>bundle_contact _ hv _ (hs hz)) ?_ b hpay (altitude S d₀ w₀ nh) ?_
 · apply bin_empty
   simpa only[tray,hx,hy,one_mul,mul_zero,add_zero] using hi
 · exact lt_of_mul_lt_mul_left (hsurplus.trans_le u.sum_rank) (by norm_num)
end
section
variable{τ₀ c₀ lo hi top fee:ℕ}
theorem subset_of_receipt(l:PlaneLaw P F d)(graph:InGraph P F H)(light:TwoLight P)
  (hx:planeX F=6)(hy:planeY F=1)(ha:0<planeA F)
  (ha':planeA F≤11000)(hb:0<planeB F)(on₀:On g s P Γ)
  (hprice:PointPrice (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*43≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178295≤(marks r (g z)).card)
  (he:(a+953≤B₀.natDegree∧1075≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)(hlift:HasMixedLift g s U₀ h τ c)
  (fit:Mixed.Fits S d₀ w₀ J h)(ht:2*h≤c)
  (b:ℕ→ℕ→ℕ→ℕ)(hprice':μ≤rate p7000 top)
  (rc:Receipt (tray F A B d₀ w₀) τ (2*h) c S J h cut I₀ R₀ M τ₀ c₀ lo hi top fee b):
  Γ.card<fee*100000000000000:=by
 have hc:=rc.motion
 have hτ:=hc.trans_le hlift.2.1
 refine lt_of_lt_of_le ?_ rc.cost
 refine count_subset l graph light hx hy ha ha' hb on₀ hprice hμ hr hs ch agree he hlift fit ht
  rc.tag rc.span rc.endBox (fun i j m=>quoteUnits p7000 (b i j m)) ?_ (surplus rc.surplus)
 intro i hi'
 exact(of_cells rc.low rc.high rc.tag rc.budget (rc.active i hi') rc.steps rc.motion rc.ceiling
  hμ hprice' (b i) (rc.cover i hi')).pricing hc hτ rc.char (2*h)
end
section
variable{book:Book}{m:ℕ}
/-- A verified chart applies to any polynomial in its whole tag and height interval. -/
theorem Book.label_bound(ok:book.Checked)(win:book.Window (planeA F) (planeB F) h m)
  (hx:planeX F=6)(hy:planeY F=1)(ha:0<planeA F)
  (ha':planeA F≤11000)(hb:0<planeB F)(on₀:On g s P Γ)
  (hprice:PointPrice (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*43≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178295≤(marks r (g z)).card)
  (he:(a+953≤B₀.natDegree∧1075≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)(hlift:HasMixedLift g s U₀ h (Book.tangent h m) (book.breadth h))
  (l:PlaneLaw P F d)(graph:InGraph P F H)(light:TwoLight P)
  (hprice':μ≤rate p7000 book.p.top):
  Γ.card<book.fee*100000000000000:=by
 obtain⟨b,hb'⟩:=Book.produce ok win
 have hf:tray F book.A book.p.B book.p.D book.p.W=book.panel (planeA F) (planeB F):=by
  simp only[tray,hx,hy,Book.panel]
 rw[←hf] at hb'
 exact subset_of_receipt l graph light hx hy ha ha' hb on₀ hprice hμ hr hs ch agree he hlift
  (Book.fits ok win) (Book.height ok win).1 b hprice' hb'
end
end Iris71.Geo.Radial.Sextic
end
noncomputable section
namespace Iris71.Geo.Radial.Sextic.Catalog
set_option backward.isDefEq.respectTransparency false
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:Decoders}{s:K}{Γ U₀:Finset K}
section
variable{d h m l t j k:ℕ}{μ:ℚ}
variable{r:I→K}{B₀ V:Polynomial K}{f:Decoders}{a:ℕ}
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
theorem Lane.price(u:Lane l t j k)(cutoff:(if l=1000 then 1257 else if l=1468 then 1748 else 1165)≤h)
  (hl:l≤h)(hu:h≤t)(hm:j≤ m)(hm':m≤h)(hk:3*k+m≤h)
  (hx:planeX F=6)(hy:planeY F=1)(ha:0<planeA F)
  (ha':planeA F≤11000)(hb:0<planeB F)(hb':planeB F≤24)(on₀:On g s P Γ)
  (hp:PointPrice (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*43≤1/100)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178295≤(marks r (g z)).card)
  (he:(a+953≤B₀.natDegree∧1075≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)
  (lif:∀C τ:ℕ,2*h+m≤C→ C≤τ→47284+h≤τ+2*m→HasMixedLift g s U₀ h τ C)
  (law:PlaneLaw P F d)(graph:InGraph P F H)(light:TwoLight P)
  (hw:μ≤rate p7000 h):
  Γ.card<charge (planeA F)*100000000000000:=by
 obtain⟨b,hc,h₀,h₁,h₂,h₃,h₄,ht⟩:=u.find ha ha' hb hb'
 have win:b.Window (planeA F) (planeB F) h m:=⟨by omega,by rw[h₀];exact cutoff,by omega,by omega,hm',ht⟩
 have hi:h≤b.p.top:=win.high
 obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cap,_⟩:=hc.ready
 have hh:HasMixedLift g s U₀ h (Book.tangent h m) (b.breadth h):=by
  unfold Book.tangent Book.breadth
  apply lif<;>omega
 rw[←h₄]
 apply Book.label_bound hc win hx hy ha ha' hb on₀ hp hμ hr hs ch agree he hh law graph light
 apply hw.trans
 have hprice:=naR0 hi
 unfold rate
 gcongr
end
section
variable{d h m:ℕ}
variable{r:I→K}{B₀ V:Polynomial K}{f:Decoders}{a:ℕ}
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
theorem weight_rate(h:ℕ):nas7 h=rate p7000 h:=by
 unfold nas7 rate
 norm_num[p7000]
<;>ring
theorem weight_ceiling(hu:h≤5547):nas7 h*43≤1/100:=by
 have hx:(nai4 h:ℚ)≤5547:=by exact_mod_cast (nc6I h).trans hu
 unfold nas7
 norm_num[p7000]
 linarith
def Price6(g:Decoders)(s:K)(U₀:Finset K)(h m:ℕ):Prop:=
 ∀{P:Ideal R} {F:R} {H:Raw} {Γ:Finset K} {d:ℕ},
  Γ⊆U₀→planeX F=6→planeY F=1→0<planeA F→planeA F≤11000 →
  0<planeB F→planeB F≤24→On g s P Γ →
  PlaneLaw P F d→InGraph P F H→TwoLight P →
  Γ.card<charge (planeA F)*100000000000000
theorem Lane.components(u:Lane 1165 1256 883 0)
  (hl:1165≤h)(hu:h≤1256)(hm:m≤h)(hs:883≤ m)
  (ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178295≤(marks r (g z)).card)
  (he:(a+953≤B₀.natDegree∧1075≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)
  (lif:∀C τ:ℕ,2*h+m≤C→ C≤τ→47284+h≤τ+2*m→HasMixedLift g s U₀ h τ C):
  Price6 g s U₀ h m:=by
 intro P F H Γ d hsub hx hy ha ha' hb hb' on₀ law graph light
 exact u.price (by norm_num;omega) hl hu hs hm (by omega) hx hy ha ha' hb hb' on₀
  (samples72 ch agree he (by omega) (by omega) hsub) (naY4 h) (weight_ceiling (by omega))
  hsub ch agree he lif law graph light (weight_rate h).le
end
end Iris71.Geo.Radial.Sextic.Catalog
end
end
section
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 8000000
set_option maxRecDepth 44000
namespace Iris71.Geo.Radial.Sextic.Grid
def plan0:Page:=⟨88021,28892,493000,1,1,35663921,1256,46683,3495,20,8,3888,3186,14671⟩
private theorem pq0_0:plan0.Stamped 0 14671 542722880476508436098692800:=
 Page.Stamped.run18 (angleRows [
  0x194e7fd17fd467d727d9b7fb772b4cb78fefdea6feb9becafedabf63cd66589ef4b5f53df5bff63bf6aff715f8dec3b3bb592a977ea6feb5bec3bed0fedd3ee7feebe08c000eec66cdefdb7bdec0fecd3ed87ee2beebbec3e59905,
  0xd7a837e9c3eb3bec97fb9fb34f64f7a37fa88fad6fb1ffb61fdef298ddcb4f5247d47fd69fd89fda7fdc27e47acf4001dc61554afdec27ecffedc3ee73eebde7a04,
  0x6f2a1f3c3f4dffbd3b49d345f3e79fe93feacfec47fb2fab5876b538ff7a72fac4fb11fb57fe4f199c003b996bdea1feb2fec33ed23edfff33d47b04,
  0xbcc47d147ec1e9252eb291f375f453f529f5f5fd57d12dbb830fd6a843e997eadfec17ed3bfabc27403]) Kq
theorem audit0:plan0.Stamped 0 plan0.stop 542722880476508436098692800:=
 pq0_0
def plan3:Page:=⟨88021,28892,446250,4,4,35648921,1256,46683,3495,26,6,3540,2905,14671⟩
private theorem pq3_0:plan3.Stamped 0 14671 450583819023665893320985800:=
 Page.Stamped.run18 (angleRows [
  0x12a30fbd5afd7a7d97ff072aa2d6b4abd4bfdec0becd3ed8bf2bb16270d0a7af5b9f7b35fb5efb83fbaf099fbb2c5bdbcaaebebd9a7dacfdbdfdcd7d009761e77ff76b00455589fd7b75fb92fbacf9b11ca3d7ff05,
  0x1af504fd317d5c7f09ea47ec47bd2d7d4ffd70fd907f471aaa6b49ef7bd7a7d94fdacfe7758aa001ddac45553bf57f7d967dab7dbefdf77efbdc60d24f5ef7b54fb77fb97f988f2cbccff05,
  0x6a9d8fa38fa95fddbcf8ed857a3dfa86faccfb0ffeee0d44003bad697af557f5cbf639f69ffa5d338771813cf7af7fb25fb50fb78f990f703bcff04,
  0x3d5ac0e0e2677e817e9abf65f2536776b57bd34fd5a7d7dffb6f0a1ddb589ef7ad9fb11fb46f958db5ba1ff04,
  0x3b82ff8c1f89c7cacdf6ff02]) Kq
theorem audit3:plan3.Stamped 0 plan3.stop 450583819023665893320985800:=
 pq3_0
def plan8:Page:=⟨88021,28892,429250,9,9,35623921,1256,46683,3495,32,8,3207,2631,14671⟩
private theorem pq8_0:plan8.Stamped 0 14671 475218686664671497159828752:=
 Page.Stamped.run18 (angleRows [
  0xc2bbf7a2cfa90fdddd14f195407f4aff551f5ebfcf3be260dedebd38fd5b7d7bfd9a7f173ab6ec12a45fbd5f7d7bfd96fdaffe7766d3dd82de7af589f5eff64ff6a9f6fdf3aa320787ffdc6d321eaf7b26fb4efb73fb95f9b920d3ceff06,
  0x1337f411f4e5fb5f9a1b053cbf47bf525f5c7fcbbb924bb995ea5cfaa4fae8fb29fe8e5d68003bac4a8cbeaaffaebfb23fb57fd2ebdd7b8c6a3def7b22fb50fb7af96cfb0bc0ff05,
  0xd2b3f7d7460b82d7f3bff49ffaf3901ab9659bea1ffa79facffe3fd9d38003bb0af48df523f5b1f639fddc8b277438fd62af7ae3fb1cfb51f980ef53abff05,
  0x203f6b32a0994d7fd147e9ce124eee67a7ffe97beae7f8775b46eed857a85facdfb12f924c1cb8aff04,
  0xf5430603bb831f8abf98bf5896f7021f0eff1c1f299f7a2af970fd4c701ff04]) Kq
theorem audit8:plan8.Stamped 0 plan8.stop 475218686664671497159828752:=
 pq8_0
def plan9:Page:=⟨88021,28892,427125,10,10,35618921,1256,46683,3495,32,8,2554,2092,14671⟩
private theorem pq9_0:plan9.Stamped 0 14671 446393191745073082594480544:=
 Page.Stamped.run18 (angleRows [
  0x65e7bfe943eab7f82f553d6b3d417f4bdf55bf5f3ff9bf291a2f7a66faacfaeffb2efe4e6959c68f22bfbd557d737d8ffdaa7ea75cd4001dd8255eaa3eb7fec4fed13edc7f1bbc7aee0a1f322af7bd847d9b7db07dc3fcec8d79e3fff730d68aaf60bf7b54fb78fb99f9b11ccbd0ff07,
  0x132ff429fa337e932d79d0fa35fa97fde9d24f8d19bfa923ea73ebaff9af774b73437bf52a7d4efd71fd927f572ac0001dd84f52e7d4efd6dfd8b7da6feb754ebdc692f7bd6a7d857d9efdb5fcc67a91dcfff7009f59ad6aaad6fb06fb33fb5dfb84fa1136f3c5ff07,
  0x34b47cf67e6cdcc4e3cd7fd0cfd407ee2e7672047eb78ec7d197d447d6dff29edcbaed69ea41fa8dfad5fb19feee3d60003bb2d3dea8efacffb0cfb45fdae99b7b829fd612f7ad1fb06fb38fb67f9bd0d2bb7ff06,
  0x14f6fe8201bfa4cfe6fff246ca343798af9f9fa65fd9bcb0edd6a6f3e867e9cfeb2bf8e7654f000ee15e8b7e9efeb1bec37fd38961eed81ef7ac9fb06fb3ff944d173a2ff06,
  0xcd8b5a0a798bfc3daa860de9d5fa48fd6dc70b5dd0f1f79e7fbe977eae3f86f5b57000ee0a9f05137deaf7ec17fe3836105,
  0x2b5440262bfe53bef367725000ee1bbe38fe3b1f95366a37704bf115f1e5f6a35f930dd50f08ff04]) Kq
theorem audit9:plan9.Stamped 0 plan9.stop 446393191745073082594480544:=
 pq9_0
def plan11:Page:=⟨88021,28892,399500,12,12,35608921,1256,46683,3495,34,10,2770,2274,14671⟩
private theorem pq11_0:plan11.Stamped 0 14671 462772073771289293734647600:=
 Page.Stamped.run18 (angleRows [
  0x1bcc47d09fe99e2a5416bef4dafd13fd4afefceb29229d2fa33fa90fae9fe77e1121a3de8ebea33eb6bec8ffcb9f5377627a8ffea23eb3bec43ed37f7bb369ee087e0af7bd61fd807d9c7db67cdc859de0fff7688bfac4aa3beaf9fb2cfb5bfb86f9f12703ccff07,
  0x795bf9edfcf9c00a1a993fa0afa7dfdd7d34e5b5e6dfe86fe9f3eb6bf9877c4f762bd137d3dfd667d8c7fc734a8001dcc97a2efa79fac1fb06fb45fe2ebdd3b9984913eac1fafdfb35fb69f99cfd43bfff06,
  0x149f5d3200924a3e70ff2d6e9246f79eafa64fdafd00bdcaf403f4cff593fc8fb9a00007735ea10fa68fabdfb0dfeabe558bbb66945bf7abcfb00fb40f96ce593acff06,
  0x113e936051263bbe64ff1a6ce252f38ff48ffb0798953bb45e7e79be943eadbf8af6a50000ee027e32833e98bead7ec17fa778f6d05,
  0x31ade012573f04eae1476231f343f44ffaa7901d00077079f65e913eaabf857615004,
  0x37b81c3c3655dff03]) Kq
theorem audit11:plan11.Stamped 0 plan11.stop 462772073771289293734647600:=
 pq11_0
def plan13:Page:=⟨88021,28892,348500,14,14,35598921,1256,46683,3495,40,6,2588,2124,14671⟩
private theorem pq13_0:plan13.Stamped 0 14671 352969542227136883197972096:=
 Page.Stamped.run18 (angleRows [
  0xcde4f9fdf486db261a4f7bd5a7f965458d6b49147ca5feb37ec03f6b5d56769a13ca07e5bdf617f66bf91c02f775962297af7b38fbc8a5c79ccfff7028fd0d217b7bd59d7d6eff31a6d9759ffdc6b0d69a5a9e57bd79291aabbaff07,
  0x1ee262f0a65bde88ff3aec425589ef7a9fffac70addad6a925fd579f7e0d5107bb584aaf7afffb2bf91cbd337affeeb05a2af2e0fbded4fe4f3e3ee53ffb606590aaacdbeb73f92d1ccba8ff07,
  0x58dc000cc5e7fff2b6aa1e65bcf487f513fb33861b3b9ad17af555f5c5fc9a4a2f70d0abd7af2fb20f910cd3b72ffeecd6684abd653f7904f30390ff06,
  0x1bd4fb9414b5ef8cf4689bac95137d387eb7df467dccb557a97fad2f8f8aba33effee335a2aaebeb17f904dd4b6cff05,
  0x28358b04657c199b03fbb6a7bd2a7c5843a7f73fff736b15515f78c0bbb333ff05,
  0xe274d806ee127e2dfe2724a5367bffb83ffb1f7f0acf2df621ff04]) Kq
theorem audit13:plan13.Stamped 0 plan13.stop 352969542227136883197972096:=
 pq13_0
def plan16:Page:=⟨88021,28892,345600,17,17,35583921,1256,46683,3495,46,8,2954,1212,14671⟩
private theorem pq16_0:plan16.Stamped 0 14671 344260816679184346791704064:=
 Page.Stamped.run18 (angleRows [
  0x98ffc039c0587a7dff2d6b91b354f7fd247e9ede058c5ea39fa88fda7c68c1897bd3afd5dffe6786cc4af7aa6fae5fecd58e1ccb557a94facffb07fe0db134003b9a6f108fca13ef5e3f649fadbf36771ad25eaabfbd877d9e7caa6c9dc6fff763569e7bd5f5f7b50f940fb1b9affee332c0aaf3eb13fb3cfb62f9851cfba4ffeeb3004aac23eb51fb73f9551ae3aeff0c,
  0x149bae08158fba592450de9cdfc6da7075acb57de89ff416d92f05e86fe9bbf5ef092d764387f52e7d537eece5c80eeda2bd277deb4ffcb4b42000eec5af241fbd5f7d7cff36c6b9dc05236faaafeb8fec63e5435dcddfffbb619b5ef567fd817d997cb07aa5c3fff719acb795ef643f7910e32395ff0b,
  0x6a6a010feb2e062cde1c066a67bf0767a1901ff5bcd07d01fe63d8078e6af3f5f4a3fa977b19bbb13d483f51ffb678f9cf7615ef4f9f583f1d94bd67fffdd98d7f948a7e9b3ef5d3f2c9ef56b3ffdd9b5a29afeadafb0ff938f77b70ff0a,
  0x300094b5300955dbce0cdbdef0655127765e76bf20ea425000eed3de8c7f45ee035eeda8e87de9d7e3727589c3bffbb60451f7ab3f8dcb3f333ff09,
  0x1e4f1027515b5410eec4b3ed66291eeed4d67c3c3586b427ff76daa1af8908d3a6cbff08]) Kq
theorem audit16:plan16.Stamped 0 plan16.stop 344260816679184346791704064:=
 pq16_0
def plan19:Page:=⟨88021,28892,454400,21,22,35558921,1256,46683,3495,68,8,2788,2646,14671⟩
private theorem pq19_0:plan19.Stamped 0 14671 434196190338497703891659904:=
 Page.Stamped.run18 (angleRows [
  0x355eb821064be2dcee22592bdfcae41a000ee014f5efb59519775808abcb9fef1b99246b5ffcdac35937b555e8e8faeb7cff06,
  0xc53eda039ad7a24ce026eed68f3dfd2e026ee32d47bd595f1a15ad64fffdc66b0457a8a8c52359ff05,
  0x3d013540b4c10ed6af873340bf705bd5e1e1af6b6fffb8dac13d789ca96325ff05,
  0x108089859804000ee657c279808fbb360a86c91cad8ff04,
  0x802001dc482c50bf7054f988808508e5bff04,
  0xd02]) Kq
theorem audit19:plan19.Stamped 0 plan19.stop 434196190338497703891659904:=
 pq19_0
def plan47:Page:=⟨75000,24618,401964,2,2,38005560,1256,46683,3495,19,8,3498,2886,12501⟩
private theorem pq47_0:plan47.Stamped 0 12501 226393669602701032374737088:=
 Page.Stamped.run18 (angleRows [
  0x583e77fe96beb43f9df9644193bfa82be9bfeb3feca3fbb7b75962387f439f4e5f58bf627f6b5fc5e4b53bb11d3fbd377d5c7d7f7da07dbd7e87aaeeeed86afc8d7cb47cdd7d007d1efd3afdebbfecafed87ee4bf03dcc605,
  0x79b2fa36fab4fe51e28e4182f9eefa57fabbfb19fedbec955dd95ef4bff56df60ff6a3fd1e32e00077315e9a3eacbebe3ecebeddbf53d37404,
  0x7af952fc4fbb88897efa0bfa93fe21df4d5d979cefa3cfaa6fb09fec5eb145ddb59a2fa957eab3ebfbed2bfb3c36704,
  0xb1fb59a7849a503e75fe9abf7a76c37000eec5a7da80fe9cfeb7ffa1f995d03]) Kq
theorem audit47:plan47.Stamped 0 plan47.stop 226393669602701032374737088:=
 pq47_0
def plan50:Page:=⟨75000,24618,376615,5,5,37990560,1256,46683,3495,24,6,2940,2408,12501⟩
private theorem pq50_0:plan50.Stamped 0 12501 189282245172814710612981216:=
 Page.Stamped.run18 (angleRows [
  0x65e753e8e3ea67f7af493d6d4713ef4cff56bf5ffff5c0a904a8f3ea07eb0fec0becf3f7ba15c71a2bd51ff7b00fb35fb65fcaed57fbacb47af5667d7f7d96fdacfdc0fce88b7de27ff759acb4abd5fff7b50fb75fb97f9c10ecbceff06,
  0x3534df423f4f3fb6f9b1c9aa7e3e937ea7febb7f9b7774c7043f42f7a6dfab2faf3fb31fe4e6d9c003b815ebd5dfd7afd95fdaefe8764d5dd6d623ca4fef7b27fb54fb7df9a90303c1ff05,
  0x192e3f3c7f4a5faf7901c03cebfd187d437d6cff27ed896001dc5bd7a57fa9ffae4fb25feae55a0003bb30553bfdebb3ec8fed5bf4bae6b04,
  0x233ea5605126a6b3e897f4cf06297769363f41ff4d5f585fc57b029776c4f7a92fad8fb1af930c7bb8eff04,
  0x1dc42a242bdc09fc507d8a898e365cff02]) Kq
theorem audit50:plan50.Stamped 0 plan50.stop 189282245172814710612981216:=
 pq50_0
def plan54:Page:=⟨75000,24618,365751,9,9,37970560,1256,46683,3495,27,6,3414,1870,12501⟩
private theorem pq54_0:plan54.Stamped 0 12501 207315431233330925701079388:=
 Page.Stamped.run18 (angleRows [
  0x34f3bff479f52dfbb39d9f02f7a58faa4faecffadb508b2a89beaabfaebfb26fe2e39458257bd587d747d8efda7fe874ab4001dd6594bd567f5cdf62df687f6dbf85dabff7045f5885e7bdec3fef6c1f70bf37a45c783ffdc60691e7af669f7b79fb98f98908c3cbff07,
  0x14dd7d14fe94df04eca9f7fa51faa8fdf5d14f027a1dfa69fab2faf8ff6dd135dc693d1b7d56ff5ebf65dfc1c9ae776593cf505f7af1fb25fb55f990f73ba8ffeedac12bd5e7f643f7b73f964f703b8ff06,
  0x3cbbfe01d0e30d3ced7d227eaae125ae236df41ff4cbf571fc1fa7a58007703def4f1f57ff607fe1bd2cf718dedef7ac9fb02fb38f960df6b97ff05,
  0x37ecf0194d2fe28d4a2eeeb7a7dfe977f5f71836ee587a73fac0f8d49985750ff04]) Kq
theorem audit54:plan54.Stamped 0 plan54.stop 207315431233330925701079388:=
 pq54_0
def plan55:Page:=⟨75000,24618,363940,10,10,37965560,1256,46683,3495,27,8,2276,1870,12501⟩
private theorem pq55_0:plan55.Stamped 0 12501 197704373270378617025338496:=
 Page.Stamped.run18 (angleRows [
  0x37bceffd2dfed0e765ecf79f3fa5bfabffe39dbd01a1a2f9fffa59fab0fb03fe9de416587af4adf549f5ddf667fd9d3aa3b9ad57a53fa99fadcfb1cfb56fd8eddbbb98a7a50fbd66fd847d9ffdb8fcd88395e1fff76891facb79ef7afdfb2ffb5dfb88f9f12703cdff07,
  0x3138f9bdfa3efd75cb0d8169f9d8fa44faadfe1dd9515b54f47d237d507d7b7f45f149cee17bd22fd4afd717d957f8744b2001dcd2bd227d467d68fd89fda7fee768ebdd98dedef7acbfb05fb3cfb6ef9a90333c1ff06,
  0x12a3f803540a2996fa1ffd45c6c99bd375f457f531fbffad9e39bd3a1f463f51ff5d1fcefc1a880077355e8cfea1beb57ec83fdb9e64000eeccd3dea27eb37ec3bed2ff7bb16d06,
  0x1223f733410a04af8daf96cf9fbfd0fc2109da99afa10fa82fdddd40f5dc26dbe86fe9f3eb67f9877c4feed9bd7a80facffb19f934c9db99ff05,
  0x51808c5fb1f95048279f3a9f9a3791238977f9f2fa6afdb9d0ce8003b82cfb1e84be9cbeb3ff93f755f05,
  0x38274441bb86ef85c5c9a600ffee23fe8648cede83ff04]) Kq
theorem audit55:plan55.Stamped 0 plan55.stop 197704373270378617025338496:=
 pq55_0
def plan57:Page:=⟨75000,24618,340402,12,12,37955560,1256,46683,3495,30,4,2646,2174,12501⟩
private theorem pq57_0:plan57.Stamped 0 12501 190481993254636130409035328:=
 Page.Stamped.run18 (angleRows [
  0x305bd7bdfb319246b2d257bdefa1af1716042a7bd64df5f7106e001dc3435692aab38faf61d1a9f7580b2d5a8f2bd5ef23a29376dffdc6b00016923cbcf3a3f949407bc4ff06,
  0xcdeb0fe73126692f5477f960850b2c955ef5f7fa9a919bb8d342557ac67ef81c020f734d34b4a79ebdef219c1973dffdc6b000492f3cdcbe91928a3b3ff06,
  0x327bcd90439ac95e9bbff2ed277012bd56df7dad10bfbb02d6f2af7acc7e4131c4de3ffb9ac6b5ad5aa79937d793d0ed399ff05,
  0x195a1c0a14cb7900fdf476d126ee35a95ea7bef1a12f066bffdd8c0255ef78b8cd1b6fff04,
  0x2532dd82800771bc747ecc9aa4cbbb0cbf46cfcd6a8ecfdd2f2ff04]) Kq
theorem audit57:plan57.Stamped 0 plan57.stop 190481993254636130409035328:=
 pq57_0
def plan61:Page:=⟨75000,24618,294475,17,18,37925560,1256,46683,3495,39,5,2504,1027,12501⟩
private theorem pq61_0:plan61.Stamped 0 12501 148883351686532070031337135:=
 Page.Stamped.run18 (angleRows [
  0x35ec2198c41b4790f7e68d5c44347914fdfeae726616aa9b7efd589951ad6a57aa4fb7b36306014f55a1f5fdfa1a89d381a5bcaf7ac77f23683c000eec05a4af2edfbdf037a4deeb1a16a4f5ebde3b2ebae2bffbb5ad6b44555ebde413cb4e5fffbac6b2c0cf1eabde90d0cc3a2ffee1ac068b47b79eab80f9453ea3abff0c,
  0xcabb71c20cf3c38ec34d2be44d20246b5206fbe8fda04a992af51dfe1809398b53d7ac3fe2ca0b9dd81179467d5dbfada3207758594bcae7eb10f910b7335fffee1ad125ebdef1a18626e7ffdb060c87d1e57bdef22a21e707ffdda133e9802d52f5e91912db92ff0b,
  0x3a98804d452c303b5bdacc181ec4727f0ee6e1a03d453f9c75b0f38d17bdfe2ed20000ee0291d7d55bfd18c2177059edebdeb73e3a2e5ace7ffb9b0e3fad4af56afde4940d0d53ffbb5b5ac455eb24f8fd05136bff0a,
  0x1480421fcbea7624d2df75c202bdf91c25dc15017e4fd3245dcc8f7bc3e36a5f6bfff765955ea57e2e2deec1bffb86d693d789cbf7b2dff09,
  0x2d4e1027129b3210001dd8f6f30d0ff732f42a378a33c7ff766657870933fec0ff08]) Kq
theorem audit61:plan61.Stamped 0 plan61.stop 148883351686532070031337135:=
 pq61_0
def plan80:Page:=⟨52000,17068,291249,1,1,40357200,1256,46683,3495,12,3,2948,2432,8667⟩
private theorem pq80_0:plan80.Stamped 0 8667 39127456048444393311665964:=
 Page.Stamped.run18 (angleRows [
  0x6b53d4f5f56df5dff64bf6affa1d6b3ac2d4bd7ae8fbd9ffdb3fdc5fdb78eceeed6b2d5bcabd80fd695f6d9f717f74ff59eb43f76b0b6f8ddf91bf954f985f9b0f9d8fbd7a9597de7bd6ddf715f7bb9fba2148bdeff04,
  0x5ebd4bfd6afd87fda37ec748aaeecb12af7bd82fd997dae7dc1fdd786dbdc6b1651eabe3eb43fb66fb86fba3f9e922b3d3ff03,
  0x16cf9ddfa4bfd69c5cd5cd1ebd397d5afd7afd98ff1732b4001dc603cf563fdec9bed4bedeff03bf7203]) Kq
theorem audit80:plan80.Stamped 0 plan80.stop 39127456048444393311665964:=
 pq80_0
def plan83:Page:=⟨52000,17068,263630,4,4,40342200,1256,46683,3495,15,3,2469,2025,8667⟩
private theorem pq83_0:plan83.Stamped 0 8667 31503399264878467124031840:=
 Page.Stamped.run18 (angleRows [
  0x192f533fd567d76ff86c68602abd577dec57ed17f43984a75b424f55a9f594fda8fdbafde768c9ddac16ade5e5d9f5ed5feddfee53e7445aef17ffb9ac096fca97cc1fcd7fd3f7f5e977e9ebeabd5ede3ef7aedba9bd1ff05,
  0x15e8ffea27eb43ff3513f32d55ea5bef607f66dfa9c7a70007762c93d5ebc7ec77ed1bedb3f03af74eecd6b10f2bdeb50fb71fb8ff9950ec3c2ff04,
  0x34a83be97feab3f7b73b3d776b4791efdeadbebbfec97f6b8561eedad65bcbd5cbf7b3cfb64f9850703a9ff03,
  0x125b8a06e15e8afea07f69f2032eec227e61eaa2fae3f924d7cb5aff03]) Kq
theorem audit83:plan83.Stamped 0 plan83.stop 31503399264878467124031840:=
 pq83_0
def plan87:Page:=⟨52000,17068,254843,8,8,40322200,1256,46683,3495,19,6,2280,1250,8667⟩
private theorem pq87_0:plan87.Stamped 0 8667 29971320329196665576309700:=
 Page.Stamped.run18 (angleRows [
  0x2f371f47dfafb99950f373f45bf539fc17b11c816fa7bd0e7d407d6fff36f069eed6f7a0efa68fabefb10feb5e6961d85e807e94fea8bebbbecd7fbbab63000eec2f5207d457d68fd8a7da97ef770e9dccd1ea7ffabffafcfb36fb6bf9a90343c2ff07,
  0x4bfe737f33ef7230a5fce87d28fecde7a68d2b5f39bf47bf555fc3fb4a3b879c7fa2bfa8cfae8fe7be1d38003bb1ef437f4e7f591f62fff9ceb277635ea68fab3fafafb3df960dfa3aeff06,
  0x14f6b809e48fef06971703ff7951f9e9fcf9c18ddd165f9e6fa63fdb5d18e5dc9e77fe937eadbf8c76f43000ee05fe65e917ea83ebdbfa378c6106,
  0x7a5e8024a77e03d6028ec6dfcb87d017e90e2672eed9e823e9f3f75f503605]) Kq
theorem audit87:plan87.Stamped 0 plan87.stop 29971320329196665576309700:=
 pq87_0
def plan89:Page:=⟨52000,17068,252332,10,10,40312200,1256,46683,3495,19,3,2020,1658,8667⟩
private theorem pq89_0:plan89.Stamped 0 8667 31828947391047608256828672:=
 Page.Stamped.run18 (angleRows [
  0x6b4bd1a7d3efec3e0c6804a93feac0faf6fe0d6500025795dfdef67bf8dc3a03b802d2a7bd651f7bdc74a8fddacb1688f2bd7bd715f289f95771ffddac03416f6a97abd79291a93c7ff06,
  0x34bde95bf516eb252c55ef7ae1fe6d2cbddac127bd7b05fbe66fe7ddc047d34d2de55ef5a07de5837bae7fffb8cb00b78bcf5edafe92d06bbb5ff05,
  0x32cbf7d453f9f36596b097bd46fd657f76766e001dc0b4f3def7b22fd0dd933bac6b59257af7b5bf91ce8f39aff04,
  0xcb5a900ac5e7d3f276a51e000ee68f22afbd57ffa65091dc61a4f55cdf78d8b1536cff04,
  0x7018c0008ffffdc157c497d8a8dab65dbff03]) Kq
theorem audit89:plan89.Stamped 0 plan89.stop 31828947391047608256828672:=
 pq89_0
def plan93:Page:=⟨52000,17068,190818,15,16,40282200,1256,46683,3495,25,4,1684,692,8667⟩
private theorem pq93_0:plan93.Stamped 0 8667 19941204110678703852064512:=
 Page.Stamped.run18 (angleRows [
  0x35ed8e230c35ef8673d891bcf423f9a75e909a5415f4b5fa9f7816844fa2f526fd4a7ed8e307e057bdeb0ffc3382a72c57af563f5d5fc9a91f3bb5a179357d5aff617fb5b4288007735ad2aa94fabdfec9bf437960ee0d5aabd5cdf627f67bf2a1da4711ffdd8d093caabeb01fbda87cae8485cafff76867fa62cd3d7bdef6c3f2da4de741ffdcd66b4d252eafab52fb72f97942d3a9ff0d,
  0xcdcada0acf5eafa058985fbe196059ad79ecfc93a8c85b57a8f3f476dc2366abde9f3f6270829765bca29fbd587fb65678eec13d4c3f7adafead2103b86a57a90fbd7efc8057bdaffff7427fd055ebd757d8dfca273a9b97ff73185d3e797bdec1feccfe5a43cce0bffb9acd356f4b47eb24fb4bf96d270b90ff0c,
  0x85a44040d3ef4f2df8bb5ee0e310c5a9c2fc4ba146d87bd0e7e72d8a44e697bd317eaedec52ee34bd4abf537ffd8e9df71a55257d45fd64fc8a5ce19e7ff76121f197f13def56ff5dff2fa0716abffdd986a555ff7b12f908df5b6bff0a,
  0x1f99204cf4b040ad58bc0612e2653efee631a771bde7e3f29eab29ee24f9fd237c5c45a5b717ff703de8efea13e362c595c37ffb82dfe9af27dfabcf91ce9cb31ff09,
  0x5e01650d3a0576f542e8073bb4583ee863d20ee1e743e1f1b463a3fffb99af786c7b406ceff08,
  0x103]) Kq
theorem audit93:plan93.Stamped 0 plan93.stop 19941204110678703852064512:=
 pq93_0
def plan110:Page:=⟨37000,12145,207234,1,2,43637495,1256,46683,3495,9,3,1632,1338,6167⟩
private theorem pq110_0:plan110.Stamped 0 6167 6112851544686724192566834:=
 Page.Stamped.run18 (angleRows [
  0xbcfcfd2b7d587d827f51f2898b2a89be9d3eafbec17ed1bf8bb25e596f3dea03eb07ebffece7edbbf3bc46d7734d55ef57ff5eff659f6bbf713f85e83b774357c507c707c9efcc27ce07cfafd12fdef545f58ff7b21fb4efb77fb9dfbe21edbd8ff05,
  0x65e753e8dbea57ebbffa178b4d32a837e97beab3ebdbeceffa3ad5d77592f537fd59fd79fd97fdb3fe9782d8001dc613c9fbeae7ebc7ec9bed63ee17f13ce8604,
  0x17989fa17fd41c78a58f353f423f4edf5affcc7bfa63bb27bd22fd4bfd72fd977f874eb6001dd82a997eaa7ebabeca3ed83f5bbe7204,
  0x126f9c6fcc3bcc8dc9e79be94feaeff8e7713f000ee0e7e37bdea1feb5fec8bfdba16903]) Kq
theorem audit110:plan110.Stamped 0 plan110.stop 6112851544686724192566834:=
 pq110_0
def plan113:Page:=⟨37000,12145,182224,7,8,43607495,1256,46683,3495,14,4,1689,1389,6167⟩
private theorem pq113_0:plan113.Stamped 0 6167 5473249867863199266862248:=
 Page.Stamped.run18 (angleRows [
  0x7974f9fdfd05bf8a03ce2fd18fd4cfefbea874dabcfa7d26fd51fd7aff41f08a2001dd695097d2ffd54fd787d997f4744e3ddb58af7ab3faeffb28fb5df988f34bb6ff05,
  0x93af9ccfcb7b8895af33ff421f4fdfb9fa31e3bb4f7a34fa8ffae5fe6bded2bbb61ea55fa9ffae6fb2af95cddb39dff04,
  0xb4b44047994fc5fb0861c05fc974f9ecfa60fda1cd524003b9b7a897ea03eb5ff94f735304,
  0xca380400fef2a7f7eb4d93800770cbf6de8d7f54f174003]) Kq
theorem audit113:plan113.Stamped 0 plan113.stop 5473249867863199266862248:=
 pq113_0
def plan118:Page:=⟨37000,12145,191008,21,24,43527495,1256,46683,3495,28,4,1412,670,6167⟩
private theorem pq118_0:plan118.Stamped 0 6167 4589443622427668934938912:=
 Page.Stamped.run18 (angleRows [
  0x294e602647acd0336f35f8603846fff0de7317595e877f366b821735bca1efa66fd57bb4ddddac954c1f541fe98b9e770dede7aa5beb3fe423264cdfffb802fad884fc9551df7af5f97d036b52ffeecc35a8a4be5dbf7914e53b69ff0a,
  0x1c4cf02021f50cb1428cf68b060587b0866b0c7765bdef9935911000771a942df4bffa977420f7007f083f103f457bd4d7cb270ed89fff733349ef78a0ab9336ff09,
  0x3b2dc099f15e415dab2980035dcd5f0366217eed68dbfde271f4b9aafffbb664a60f89c93526e5ff07,
  0x327c09dc725670b000ee6f61afa0f77095f6d080850265dff06,
  0x1600007f8006e0000ff05]) Kq
theorem audit118:plan118.Stamped 0 plan118.stop 4589443622427668934938912:=
 pq118_0
end Iris71.Geo.Radial.Sextic.Grid
end
section
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 8000000
set_option maxRecDepth 44000
namespace Iris71.Geo.Radial.Sextic.Grid
def plan1:Page:=⟨88021,28892,471750,2,2,35658921,1256,46683,3495,22,8,3678,3024,14671⟩
private theorem pq1_0:plan1.Stamped 0 14671 501796879860875059200810208:=
 Page.Stamped.run18 (angleRows [
  0x5a9c9fa27fa82fad9fb2aff8ebd6d89ea41fa8ffad9fb1ffb5efdcf1184087d0af7a91fad3fb11fb4bfb7ffcaf45d5dc057aa3fef607f673f6d5f72df7ded3800077358b7abdebebecafed63ee0bee9fecbe08805,
  0x3cdbfd19fd557f18ef072d6f7a09fa69fac5fb1bfed1ea5506f1d9fbd3e7d657d897daaff1782c4ee0af7a82fac6fb07fb43fb79fcef3db0003b99a2bd45fdebfbecd3ed9bee4fefbd87f05,
  0x31e7f2f7f401f505fbefb3228bcf3fd267d56fd84ff5bf4296eda9e853e9a3eae3ec17ed2ffa3bd66000eed6de5e9efeaffec03ecf7edd3f3bcc7d04,
  0x1261f383f49ffb5ba79abb1e703e8afea4bebd3fa6f9950776c4823e973eab7ebebed0bfabb86503]) Kq
theorem audit1:plan1.Stamped 0 plan1.stop 501796879860875059200810208:=
 pq1_0
def plan4:Page:=⟨88021,28892,442000,5,5,35643921,1256,46683,3495,28,6,3730,3060,14671⟩
private theorem pq4_0:plan4.Stamped 0 14671 463119579254406839218520784:=
 Page.Stamped.run18 (angleRows [
  0x2c9ea43fa89faccfb0cfecdf548d68f3deacfebabec7bed3bf3ba25f769a25e537f57d7d93fda8fdbbfdf772e1dc14fd1a5a9eaf7b2cfbdb9fdc9fce68a65e47ff719668b4aabd6a5f7b8dfba7f9a114a3d2ff05,
  0x63de813e997f617193103d445f7ab3faf8ff4dc50d96554c7f7ad8fb0ffb43fd4e7167ac2d3cf55e7dec6fed1fedc3e653e42ed7ffbacd6b22abdef697f7b8ef96cfacbc5ff05,
  0x6159f9c6fa30fd2fbe0dd853f9f497f52ff5c1ffdb226000773455257deb17ebffecdbf639468ee31a29ef5c9f7b3ffb69f964e10bb0ff04,
  0x12eff3dbf98367133bb5a9d1fbd3b7d62ff0fea697dd996af7ab6faf1fb29f948d37b8dff03]) Kq
theorem audit4:plan4.Stamped 0 plan4.stop 463119579254406839218520784:=
 pq4_0
def plan7:Page:=⟨88021,28892,431375,8,8,35628921,1256,46683,3495,32,9,2961,2430,14671⟩
private theorem pq7_0:plan7.Stamped 0 14671 444775354712670829445699454:=
 Page.Stamped.run18 (angleRows [
  0x37a74fe8fbea97f8375d3d043f4a7c7e933ea8febdbfa1f865932af4a7f541f5d3f65bfd9d0a93bac554aff539f5bbf637f6abfb1da3480077596a435f54bfd69fd867da0fdb8fe47830fdc0f7eb0b79ef7b03fb33fb60fb89f9e922fbccff06,
  0x12dff3f7fa0b8092b3cd97d117d477ef4ea2766f5e8d7ea47eb9ff9c77f427762f5207d487d6e7d91ff8738b0001dd68f7bd46fd68fd88fda6fee760dbdcdad6f5529f7b07fb3dfb6ef998fb2bbfff06,
  0x1273f39bf97b7392b3cc6fd017d3a7ee1e8676eb5377f43bf4f9f5affcafbb27bb82afa3d459f4fff59df631fedcbb28007766d2bdeb2fec33ed23f7bad6005,
  0xd9b8604c7d7cccfe34d904a5e77fe963f657342a6edaf5017d337d62ff1eeda90001ddb15e9dbeb17ec43fe3915605,
  0x8753408047de56bf016a427709b7cdc7d1bfeb1e4470eedb27d7e963eae3f897644604]) Kq
theorem audit7:plan7.Stamped 0 plan7.stop 444775354712670829445699454:=
 pq7_0
def plan10:Page:=⟨88021,28892,425000,11,11,35613921,1256,46683,3495,32,8,2854,2342,14671⟩
private theorem pq10_0:plan10.Stamped 0 14671 494049300667392076010197184:=
 Page.Stamped.run18 (angleRows [
  0x117ef9effa5dfd8fca0d9a7bd11fd3e7d68ff21ed284355e90fea3beb5bec6bfbb905206bf42a17faa6beb67ec53ed33f5ba96d7735a2bdef5b5f61ff683f6dff8dddb57766b56f3d7adbfb0bfb38fb62fb88f9f13cf3c8ffee60d692ab8feb34fb5afb7dfb9df9d52ec3d1ff07,
  0x5e71be8eff55f142a6de7a05fa63fabdfe23d750c2bde9ebeb1bec37fdb894370de548df515f597f613f685fb9d2b37702792cfdeb3bec17ece3eda3e6a40caee3ffba0f7eb1a4af7b07fb34fb5efb85f9dd32f3c5ff06,
  0x6463e65fe84ff466fd3614f27d23fd537effea270ec46ffef4c9f567f5fdff9c0a9f7347a8cbef577f5f9f671f2d9cb073fffdcc625ef7afffb33fb63f958db33b4ff05,
  0x7aa983c1c961f9e6fccfb889594e07d147d467eebe8474001dc2f3f1f49bf53ff5ddfcdfbc2ff76cc48b3eab3faf4fb31f960df8b9aff05,
  0xeab7606648fe6cbf1eec2267767998fa05fa6ffdabcc90fb9b4f7a92fae2f8eca596770ff04,
  0xf10221102]) Kq
theorem audit10:plan10.Stamped 0 plan10.stop 494049300667392076010197184:=
 pq10_0
def plan12:Page:=⟨88021,28892,374000,13,13,35603921,1256,46683,3495,37,5,2854,2342,14671⟩
private theorem pq12_0:plan12.Stamped 0 14671 406276945766675847833329720:=
 Page.Stamped.run18 (angleRows [
  0xc8f5217e8ad9e42c14f5477df9b2e2a00979eaebfb17fccd98ec00b78f5582fd699f79c5a2776b162d24bcb18f9aafde5636b0e93ffb806facb2c822a79ebd794d2ca3b6ffeeb1ad6b0b2d2ded53cf579654e83c3ff07,
  0xc4733ef99f588fb594a37faabbfb31d34605bdbd7ab6befa5ae1d0007746b5a8aaf7bdf038448ee58596ade557bd6d5f26211973fffdd966b5acb428f4f7a9291aabb3ff06,
  0xc93dbf903480d9ad2a95bea57fcb0a347760b52f7bd7c7eb6a279dd8168f2f5ef78d8b1137dffee61ad62d457993fd792502d39aff05,
  0x32da9c8284dcfe12cd02ecb4a8d7e9e3feaf532eec692af567f78d4997344ffee6359693cb7feb2ef925031375ff05,
  0x3398804d3ddcc741a001ddb457a57fd39b78e3bb1825ead6f8bcb97b37ff04,
  0xd02]) Kq
theorem audit12:plan12.Stamped 0 plan12.stop 406276945766675847833329720:=
 pq12_0
def plan15:Page:=⟨88021,28892,314500,16,16,35588921,1256,46683,3495,44,6,2996,1231,14671⟩
private theorem pq15_0:plan15.Stamped 0 14671 302500087437095132143237800:=
 Page.Stamped.run18 (angleRows [
  0xb5606cc01ad6f2853f31eae2235aa87fefaa3749335ade5ef547fe18b18b58957a9ffbf16725e5847abd66fdf5b553276b1693d5ebcfef99b61f00077034b7957ac4bece7f0b7e58ee0356953def5a7fc846475c6fff734d682957af7bc7a756dcd7ff4c35960557ab56fbc8a8861d2fff75acd32c4ded4af3de9311eb3afff0c,
  0x5a896e01da7bab8d43449eafc7da3c6415e913f466d11f35aaa49fbfc60850ecd257a88fbf465662eeb052f55d7d76fed69483dc6b44f284faf621f2297276c5ffddacb24af560bf4766891bbfff6c319a55ebded1be4242bee1fff76b3581694f5eb5cf91cfedb95ff0b,
  0x4a008f4ae2062ce6040663d853360703d441f9b75b8ebad6f28a7efac3781680077596f2f7aaafeec6d0bbb029ef54df78ccab833dffeed125f60f3d5697de473fd4d63ffb66b01555f9f78dcf5236fff0a,
  0x400406fc94a3a24dbd5bb961ac9ef2e430e76d1e7e3f2569925eeda9ea4ef8a4814aed9ffee64aa52fbc5457ed857ff7346bfd68bde8d0d99331ff09,
  0x8a5b81388758808776de6bb0a0b7701bf44e57c5a4488b3bfff746c78608b35eb0ff07]) Kq
theorem audit15:plan15.Stamped 0 plan15.stop 302500087437095132143237800:=
 pq15_0
def plan17:Page:=⟨88021,28892,458500,18,18,35578921,1256,46683,3495,45,8,3420,1404,14671⟩
private theorem pq17_0:plan17.Stamped 0 14671 545252570979362316874727424:=
 Page.Stamped.run18 (angleRows [
  0x6539ff8eb500d35bc77fe8f3f4aeea305a7a8f3ea33f6bf1f31057a3dfbd647fc68c68cd4af4fbf579f5f1fd1b2239a0f54eff7ae8fb1dfdaded29cd685e4e5f56dfdeceff3b8e53ee34257bdef655f6a9f2618e373bffdcc595bcf5637d637f687f6d1f34a2df753ffdd06bf58cb5b79ebdecd3ef6f3f36a69b767ffdc01fd689cfa62c92f3def7b89f9b936c3bcff0b,
  0x7ad97d8219e653f03e771b03df49aefa11fce3b34dd87bde9aff5ef0a2733ca1bfa67fab0fdebcd8fdd84f7a63faa5fae4ff0d6124003bacb554bff7ad6fb0efe0dc977b8d6957bd657d7f7d97fca86ba5c37ff71b5b657aaffef63df695f2d9f6572fffdc335ad47bd62bf7b62f948ff03a5ff0a,
  0x2216a40da53bee5e4517279dffc8faac6d8bde91ff4fef22373479f7fbd4a7edfe4871dc15e91bea33eb3fe442df6d2bffb83cfc5bfdbc407f5427d617d7efce896cdb3fff736b693d581f7b25f920eb5b7fff08,
  0x4fd49022c1e0a0571ef85b42093bb49bdfa1efcf9b58cbbb2cbbfd445f4ebf21166c5e21ffdc12fe3246bf7abef918bbf33dff07,
  0xde03128600fffb81c7e16ccfff05]) Kq
theorem audit17:plan17.Stamped 0 plan17.stop 545252570979362316874727424:=
 pq17_0
def plan20:Page:=⟨88021,28892,454400,23,24,35548921,1256,46683,3495,71,10,2490,2586,14671⟩
private theorem pq20_0:plan20.Stamped 0 14671 438020492549306769366974880:=
 Page.Stamped.run18 (angleRows [
  0x1aa2dbc0711bafc2f9c45c6af527fe98dbc44eeb12f5eacffbb2532eeda12bdeb1fef1c16ad6abffdd6635ad4bd7b2ff908df1b78ff06,
  0x10e02d53ee28384e0fe1dcec2eeec4f7a54fd39b84b3bb5a4f7bd5b7c6856dd93fff73306a5ef78b0b35b58ff06,
  0x4b80b559b9c0eeb5ec459ec53b9a5ea58f89c7d506e4ffee087f5b09eac0f8f4bfa32bff05,
  0x13298082c575814003bb5abe28d004ddc027ccc578a88354eeaff05,
  0x1a96a04ee04feab65de1eee133f08747f1b688ff04,
  0x38552cc1bb81df887f89c927ad67ff04]) Kq
theorem audit20:plan20.Stamped 0 plan20.stop 438020492549306769366974880:=
 pq20_0
def plan48:Page:=⟨75000,24618,383857,3,3,38000560,1256,46683,3495,21,8,3378,2778,12501⟩
private theorem pq48_0:plan48.Stamped 0 12501 208428789092529623525803104:=
 Page.Stamped.run18 (angleRows [
  0x34a7fce67d237d5dff27f088e463fe7dbe96beaefec57fb37a956765504fd307d59fd817da57f577ec0eec95097d2ffd54fd787d997db77ea798eaeed9911f956f9a6f9effa2ef9eb8fec7fed5bee23f1bd6aa05,
  0xc477e687e88bea7ff89f784664b77cecfd20fd537d82ff5bf46b0ee065fef499f547f5ebf683fddddb1800776379e963ea8beba7ecb3eda7f63ca7804,
  0x51fcb57e2edcc44de5bfe7e7e9fff7e76a3a7729b8fa26fa90faf4fe9fe713ddcc4f4fdea63ebb3ece7fcbb75704,
  0x1e3f7475409b134f9c8fa58fdc1d60d9dcc69be853e9ffeb9bfa1f944f03]) Kq
theorem audit48:plan48.Stamped 0 plan48.stop 208428789092529623525803104:=
 pq48_0
def plan51:Page:=⟨75000,24618,372994,6,6,37985560,1256,46683,3495,26,6,3232,2652,12501⟩
private theorem pq51_0:plan51.Stamped 0 12501 197722475474324790311110896:=
 Page.Stamped.run18 (angleRows [
  0xd6593ea17fa6efac2fe21d6130b4f7bd4bfd6dfd8dff571494e04f7bdeba3ec7fed47f4ba852ee69a55517f5787ded33eddbe633d40eefffbac6b5a8f7af7b4afb6ffb90f99d12d3c8ff05,
  0x2f3c1f973688d05ef49bf54ffbefa418b5a4f5fd501f591f617fe1c0a8bb80f3d307deb67ec4bed1ff53a260ee6d6b53d7ae9fb19fb46fb70f9a5170bb7ff05,
  0xbccc7e20d4632138bf451f50ffb8b9b1bbb968e57de99feacbebebfe37858eed86f2f7acefb08fb3ef954d96b9dff04,
  0x9dfdd3cce28ee6f79fcfa63fd8bc80e0003bb66f2953ea87ebabff36d5703]) Kq
theorem audit51:plan51.Stamped 0 plan51.stop 197722475474324790311110896:=
 pq51_0
def plan53:Page:=⟨75000,24618,367561,8,8,37975560,1256,46683,3495,27,9,2793,2295,12501⟩
private theorem pq53_0:plan53.Stamped 0 12501 201520613547047516231793798:=
 Page.Stamped.run18 (angleRows [
  0x14ccfd157eb4e644cb291f383f46ff551fc4bb7a38a75be8efea73ebe3fa6794487079e4fa3cfa91fae3fb2eff4eb17dddad3de8efea1feb43ec5bed57f7bbd6feedac57a89fac9fb06fb3ffb74f9b5093bc9ff06,
  0x25afe813f4c71f256bccffd0d7d497f02eca786bcde7d127d44fd74ff41f1a9a001dcb2e3f5147d40fd6afd927fd750da001ddb0a8e3ea0feb2fec43ed43f83ba7205,
  0x9ffb019704926ff3b3f9df84923a97af9fbfa79fddfd64e9dc7bd05fd3afd6cff36f0c8c001dc19fe1e88be9e7eb37ec77ff3a36e05,
  0x1e91e180763efe6a3f28eef2576f2a5f3b3f4bbfb6fa59f000770b3f6a803e9a7eb3bf9677f5c04,
  0x1cabc013b8c0fb139546bb833f8d4f97af8dc9d11ec7ff03]) Kq
theorem audit53:plan53.Stamped 0 plan53.stop 201520613547047516231793798:=
 pq53_0
def plan56:Page:=⟨75000,24618,362130,11,11,37960560,1256,46683,3495,27,10,2292,1884,12501⟩
private theorem pq56_0:plan56.Stamped 0 12501 212732695344659369405488800:=
 Page.Stamped.run18 (angleRows [
  0xf2f3f42ffabf9c141e623e837ea37f82f6e38131ff405f4e5f5b9fcfbc8a33b464fe7e7e973eaefec57fb2fa85c770bcf8fd257d507d797d9f7f8772c9ddb55e8ebea27eb57ec73ed7be683fdcf17fc003bb66b79ea0feb1bec1bed07ede3f3bcf7f07,
  0x17de543e7dbf4b7283752cff3e3f4f1fbdbb29b325d3e7afe97feb3bf99f8a4876a9e4fa4bfaadfb0afebbe913ddc29defa3afa93fae8fb36ff4ed984003b81bf8cbdea27eb4fec67ed6bf7bc37706,
  0x383ee0e9a127923f9d1fcf7c589da513e753e983f7275a3776957f9d2fa4afabefe51e112ddc163f9cffa38fa9efafffeabe7d74003bb60f0fdea43eb93eccbfdbb36306,
  0x129f617388931e1f351f96f8112ba47be6d3e91bf6974e38776bcdbfd1a7d567f1bef888001dc1b7d873be8d7ea63ebe3fa879b6a05,
  0x14c041d7d3ec7e24e2e3e5ebf1c6eb26773cc87d157ebde8260001dd8befbde8afea8bf897755205,
  0x126c08003b97171c57b8aaf85c72c2662ff04]) Kq
theorem audit56:plan56.Stamped 0 plan56.stop 212732695344659369405488800:=
 pq56_0
def plan59:Page:=⟨75000,24618,296946,14,14,37945560,1256,46683,3495,34,6,2284,1876,12501⟩
private theorem pq59_0:plan59.Stamped 0 12501 153663958242637036711599936:=
 Page.Stamped.run18 (angleRows [
  0x65e7aff286b11d34f5137d3c7ec6e2060d68f7bd497d6a7fa6987ae04f5ea97eb7bec53f7b754a000eec2d2bd567f7b14fb41fcce458fb810f8d16f2bd5d5f7b3dfb63f9ad30fba5ffeec19622abdef7b7ef92502d3b5ff07,
  0x3ce1fe2ed2a342363f7a5efd63bfcb015ef4fdf587ff5a09a3bac27af7acffb08fe2db51b8d079eaa5fbd857d9cfca07d9dc5fff75b586ade5ef7b39fb5ff9610b03a2ff06,
  0x20d67c0c4cb7e08cec2cd6f5e90bf4d6ed26735abde9a3eac3f7af353deeb0f290fef581f5f7f2618f36cbffdd8cd15e5a5f7b32f918e74386ff06,
  0xcb3ab00a8b1fddcca42aeca717e893f406d82e000eed37a80fe947ea73f7272855ee33154f5f7af1f8f4bfa35dff05,
  0x51a0804c4abed5e291677099efa02fcc7b04bfbb60f7a8df8ac9b6b71bff05,
  0x1e031280111bffb81bf85cb455d41ff04]) Kq
theorem audit59:plan59.Stamped 0 plan59.stop 153663958242637036711599936:=
 pq59_0
def plan62:Page:=⟨75000,24618,411380,19,20,37915560,1256,46683,3495,55,5,3370,1383,12501⟩
private theorem pq62_0:plan62.Stamped 0 12501 184140693746565196425670140:=
 Page.Stamped.run18 (angleRows [
  0x16b5d7d42d81ef130083596a5f92ad1c62cb53cfad73913b0d16a55f2b1428eeda341252d1f86c4d859bfff76005a295515961d6a7ffdc30135fa2d5bc79788e9569b57ff761ad6002d5bdbca91124b37dff09,
  0x953418106f5b6dc86025f5c6a16d643dd9470bbb80297dcb407bb80229e87c834302ffeeb0b3f585a4aa8e4e31b29ffee4307d30022a78e50eeb48ff08,
  0x1b49d026520ae610d68dfe050e000ee444fd5a7f49acdfb985a9787c998ab5ffeec31a12884b34aefff07,
  0xd80bb18d4842bbb59090a581b99ffdd8c1cdf888b5ca42ff06]) Kq
theorem audit62:plan62.Stamped 0 plan62.stop 184140693746565196425670140:=
 pq62_0
def plan63:Page:=⟨75000,24618,387180,21,24,37895560,1256,46683,3495,58,6,2492,1181,12501⟩
private theorem pq63_0:plan63.Stamped 0 12501 167417411354794590055819200:=
 Page.Stamped.run18 (angleRows [
  0xc82565060b2f7a41d84f81725881627bea95146b5a95faace1d71a12f29cfdcbecac003bb0b253d7d2c7cd7b83424abde292048cf3ffb96021e55ef1719a06a9ffdc60d699ffa2a79867d26a41d6d1ffdd8300d16f6f2a8e8fad37aff0b,
  0x11c980269e354c1da31377425897eb2106188f7e51c26e01e52dff55904bddac5bdbc993e1a93305efffdcd344abde282ad2c6fffb816fac643fe0a9eaeef94d172339ffeeb18346f6a9e8d4db0353ff0a,
  0x447f0202bf4dda8228b2bddd00a625efc7018001dcc95fd4311f7658a7a1e1aeeb0fffb824fdb42af4605dc1797ff6b6b1a1578a0d74319ff09,
  0xca023229701bb6ab65c210000eec2bc98b87fb9a1e85c891fe7fffee0cff58d28a4c3aabfff08,
  0x25008007765951b18ee68345eae5b4ffee6c0447cf0627ff07,
  0x1]) Kq
theorem audit63:plan63.Stamped 0 plan63.stop 167417411354794590055819200:=
 pq63_0
def plan82:Page:=⟨52000,17068,266141,3,3,40347200,1256,46683,3495,14,6,2248,1840,8667⟩
private theorem pq82_0:plan82.Stamped 0 8667 32055696288007821397559400:=
 Page.Stamped.run18 (angleRows [
  0xd79b0fa34fab2fe4fe28f0159f9cafa38faa3fb07fec3ead55d94e9fd1a7d48fd757d9e7fa77cbcee0f7a2bfa7ffad0fb1bfb60fdef2da1dcc587c7e7cb37cdf7d04fdea17eafbec0bed0bedeff43d5b305,
  0x24df3bdfa3f9791b7987fa12fa98fe2bdfce9bd359f43ff51ff5f1fd5bd2a63b2f7a1ffa80faddfb32ffceed59dcd6a897e9e7eb27ec57ed6ff8bc96705,
  0x18d0f998fcb7c3c9418fde567e7b3e9ebf7ff734776a633e813e9e7eb9ffa5f9f4d77053f06cfe85be9dbeb4fecabfbbfb76d04,
  0xc7f27ff86372913891fcdffd2bfee6ec86eee06be65f3e7d3e9a7eb67fa07985e03]) Kq
theorem audit82:plan82.Stamped 0 plan82.stop 32055696288007821397559400:=
 pq82_0
def plan85:Page:=⟨52000,17068,258609,6,6,40332200,1256,46683,3495,18,6,2289,1887,8667⟩
private theorem pq85_0:plan85.Stamped 0 8667 31257514622120601655551672:=
 Page.Stamped.run18 (angleRows [
  0x34a07ce4fd27fecfe846eb7bcf9fd307d647f28efa82c4d5fd057d337d5ffd897f5ef3cb2eec3d42df4cff56bf5fff689fcdda33f7663cf7ab3faf4fb31fb69f980ef4bc3ff05,
  0x433e677e8aff5a73033179d4fa46fab3fe33dccedd8bcf8fd28fd577d82ff54f30a4001dcda5087deab7ebe3ecf7fabb16604,
  0x5bfd90cca24c687cb57d00fe94e366ae5363f453f539fc23b41dbbb6d5e917ea8bebeffa67934c04,
  0x528c3208e92ff9d1fcdfc04a1dc1cfd6677e857ea2bf7cf5d4f03]) Kq
theorem audit85:plan85.Stamped 0 plan85.stop 31257514622120601655551672:=
 pq85_0
def plan86:Page:=⟨52000,17068,256098,7,7,40327200,1256,46683,3495,19,6,2280,1875,8667⟩
private theorem pq86_0:plan86.Stamped 0 8667 31295102828526520915449600:=
 Page.Stamped.run18 (angleRows [
  0x25df36ff47bfaf7991a33de7a3e953eaf3f8ef724063de813e97feadfec2bfab79751776b550afd32fd597d7dfd9fff475ed0001dc60f7aacfebcfecbbed97f53c06a05,
  0x18f7f988fa16fd41c78d5bd38ff473f54dfc33b39e3b279eafa49faa5fafcfe97e4148003b8c7bdeaa7ebcfece3fabab5b04,
  0x253eb6e43126952f9eafcfbc189dc79a3fa1afa8dfdf5d6cf5dc03fd9bde8f7ea67ebc7fa178a5b04,
  0xd00be40ae229f36ff9577513bb82cfb6637e817e9ebf74f4e5003]) Kq
theorem audit86:plan86.Stamped 0 plan86.stop 31295102828526520915449600:=
 pq86_0
def plan91:Page:=⟨52000,17068,236012,12,12,40302200,1256,46683,3495,20,4,2058,844,8667⟩
private theorem pq91_0:plan91.Stamped 0 8667 27908078744001876227991936:=
 Page.Stamped.run18 (angleRows [
  0x5cfaf7a0afce5b54b9a5e83fe9abf60f132f61ea11fa62fab0fdf5cfcfccb7af4b7f545f5cbfedb024309ebd4afd6a7d87ff36f28e69bc423f5eb13ebf3ecc3f5b8c5a732d1e7bd5bfdec73ed2ff339c59000ee996a5ebd6e7decdfed87f13a969ee0125ef57dfd937da77db9fcc48479d9fff76b6b260fe3cbd7b16fb3dfbdc17ceaa26dde7ff761ac113d5ef7b73fb91f9610abbc3ff0b,
  0x1a58be757f22eb22865e78be90ff50efa2d0af481f529fb8f969702bd1efd447d687fe6a47ee5a5ef4fbf57ff5fdfd9b7a5bb989e7a74fbd75fd91fee708a7dd322bd549f5b7f61ff681f2e9d2972dffdcda393e25e533f59bf7b2cfb58f9c92923a4ffeec3591e7af63ff7b6df944fcfbafff09,
  0xf5af00040996fc23a1c5989affa18fcfbb78a457a1afa73fd93c64b5d8aa1bfa6bfab7fe01d0d04003bacb7a86fef551f5d7fe5b1ae7766a50d7d537f5b3f629f2b9e726f9ffdd9815ead0fb05fb37f938e1538fff08,
  0x6601681dab05452fee8e541505d3e797f29ebc25770a7bfe93ff55f0131eec5ef495f539f1c13eeae65ffddb35bd7a97fadbf908b3db57ff07,
  0x2000b00003ffb81c5207cc4ff04]) Kq
theorem audit91:plan91.Stamped 0 plan91.stop 27908078744001876227991936:=
 pq91_0
def plan94:Page:=⟨52000,17068,204170,17,18,40272200,1256,46683,3495,27,4,2084,856,8667⟩
private theorem pq94_0:plan94.Stamped 0 8667 24636237943151647853933056:=
 Page.Stamped.run18 (angleRows [
  0x36af7e32c88b15419f983588e9ad5ef4cbfab378149ad2f534fd54ffa6406eb0554d9f56eff16886aed6b457af7b07fd6d84f0003b96d2d4f55a1f7b29fcaddd67b81a45e7abd7ef689f251b21713ffdc61a5c3e1e5eac53ef6b7f2ea55d731ffbb35869a2555997d7918fcd3a5ff0a,
  0x6452ca83012f97b7f8a0686f4eefe37d1c3cd678f9fd217e8edae62c5bc813ea8dffcc34d1dcd6b7abdeb23fab363beed623cf51bf7af6f914b97355ffeeda2cfe22bd57df7b1bf95505436effeed6359155ec57e8f4eb1b83ff09,
  0x2e011695040c57cbde0c6bd81f3307b9a7a867f35eba24000ee6b79ef4dffad77b9f7735a7918fdeac3e3e3072c97ffb9b06f2f7ae8f8dcc97b49ff08,
  0x7f368096975ac07770f7471c097734f3d9f118ea44d33ffdc163e1bd78a8994e6e1ff07,
  0x203]) Kq
theorem audit94:plan94.Stamped 0 plan94.stop 24636237943151647853933056:=
 pq94_0
def plan95:Page:=⟨52000,17068,285223,19,20,40262200,1256,46683,3495,38,6,2292,940,8667⟩
private theorem pq95_0:plan95.Stamped 0 8667 28252525746249790937229600:=
 Page.Stamped.run18 (angleRows [
  0x1322ad8215c6f682b4603ef66551862f7c8fa884c2bd1e7e8edb83ce0af7a7dfd8bc24a0003bb5a9ef7ab1ff6cb107bb16aa98fea87eb73e49306ad27ffbb36261f53d525f7afff94ceb7360ffee66b0aaf7b20f8e4cd4374ff0a,
  0x34d090212eb68089edde2c0a37af88b418938de385f437f9c76218800776b79ef4c5fabb7b1ef7029f0b1f0bd4adf539f299abf63dffdd98d3d7ad0f8c8a9ab3eff08,
  0xa7011c15c00d9ec1dfc0b7764c7fdf9cc040001ddade9f5fca3aa8d3b832f987a4ff8cc954dee4ff07,
  0xbc05c85a440c001ddaa15c51aee0d7e205f78b488ea63cff06]) Kq
theorem audit95:plan95.Stamped 0 plan95.stop 28252525746249790937229600:=
 pq95_0
def plan111:Page:=⟨37000,12145,189370,3,4,43627495,1256,46683,3495,10,3,1620,1332,6167⟩
private theorem pq111_0:plan111.Stamped 0 6167 5573702343215479254191250:=
 Page.Stamped.run18 (angleRows [
  0x1a7bd0ffd3f7d6cff2deee84655e933ea6beb93eca7fb39f527061f5a9441f7aa7fae7fb23fb5bfd6edddddc04f539fdeb9bec73ed3bedeff13c66f000ee3143f1aff241f2dbf359f3c7f42bf7bd4afd5dfd747ded13edbbee53ee3d1f905,
  0x6a653e7efe97feb03f8d76b496b5ef467f509f5a5f637fe9cc2b3b8d2bdea5beb67ec63ed4bf6bb360000eed109f5ade7aa9beb7fec57ed23eddbf1bc39104,
  0x24b7e70ff2b6e12465e747e8f3ea8ff8275c3d762bd0bfd367d5f7d867fe722a8001dd996f5ea2feb3bec3bed2bf73ae6e04,
  0x1e5a7f076ac1871341f427f505fbafa51d0007766a817e96feabbebfbfa47896003]) Kq
theorem audit111:plan111.Stamped 0 plan111.stop 5573702343215479254191250:=
 pq111_0
def plan114:Page:=⟨37000,12145,180437,9,10,43597495,1256,46683,3495,14,2,1526,1254,6167⟩
private theorem pq114_0:plan114.Stamped 0 6167 5402781497146840858193884:=
 Page.Stamped.run18 (angleRows [
  0xd693def7eaca4941a255ef7b1afccda4d5ddad6b429e7ac3beb53fbae4157b600b492f3d7bde3d352eeabff7659a6b5a6ad253cf7a93d249bbcff05,
  0x2cc57d8d7440d98954c9f545fe18a9883453d7adcfbe96bc67dc02d29ebd64bf78f8c0fb89ffee61a6b5ab52f3d7b74f94512bba5ff05,
  0x2cf5fccae1e1aaa40fbfd5fc4a001ddad68aaf58ff5f1fada8a9f758d6b44f3deb3ff910f90382ff04,
  0x6d7b6f86c3ddc697a977f516e42bee6343cf7ae7f8d4c56b44ff04,
  0x1]) Kq
theorem audit114:plan114.Stamped 0 plan114.stop 5402781497146840858193884:=
 pq114_0
def plan117:Page:=⟨37000,12145,198240,17,20,43547495,1256,46683,3495,18,2,1574,646,6167⟩
private theorem pq117_0:plan117.Stamped 0 6167 6845645857958061892694788:=
 Page.Stamped.run18 (angleRows [
  0x3097c89a144804f5faada176b16a79efb18b132da16a5e59bf6568266d6b26f6955eb036232776b059094f55edb7b39eed6b165a5a93cf57914cebb8effee0005a2b793d578f500a39effee35ac018ffad5a47b7a79e9756c93abffeed6b068d6b404b78a5e7955727bb5ff0a,
  0xc56bb881268b06e550e0257f4ae44d965bdbd7b82fe270d696f3d5f433029000ee35a6adede9ef626aa91dcd34d11ede9ef4766875b8fff70c1a9f0b5bda94f79a9fcb29c61c37ff7011f4d61a68d5a49e5e95144ab98ff09,
  0x426b6021a5cfc3c16d69594b4909b90edf44abf45c657dd816a5ebc4e3ead8e7ff734d68a55ef1799e468dffdc037d60d65a295e9090af366ff07,
  0x191b3f015ad612ed86000776b2b0f66424eec5a79287c5457e161fff663591e7890cf6b07ff06]) Kq
theorem audit117:plan117.Stamped 0 plan117.stop 6845645857958061892694788:=
 pq117_0
end Iris71.Geo.Radial.Sextic.Grid
end
section
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 8000000
set_option maxRecDepth 44000
namespace Iris71.Geo.Radial.Sextic.Grid
def plan2:Page:=⟨88021,28892,450500,3,3,35653921,1256,46683,3495,24,8,3540,2910,14671⟩
private theorem pq2_0:plan2.Stamped 0 14671 461773356798182004275346720:=
 Page.Stamped.run18 (angleRows [
  0x32bd0bfd397d64fd8dfff7469e9bc78bef4fff595f621f6a3fc5ddb1b097bd41fd62fd827d9ffdba7e6792ceeecb25ea83fabffaf8fb2efb60fb8dfc0f4e03b98d1e5ef5e3f7b4ffb7afb9ff9ad04dbdbff05,
  0x1365f457f53dfc2fb51b010fadef3f5f4b3f56bf617fd67ce30ac7bde9b3eaebec0fed1ff93b6587758af7a74fab8faf9fb36fb6efd2f1dbc003bb32cf3deaebebcfeca7ed6fee27f0bd28305,
  0xf2fbf3fbf4f5fbc3ac9c34f3b3f47bf53df5f3fd33ca26bb655027d2c7d547d7afd9eff6764c6001ddb5a5e9b7eac7ebcbecc3eda3f53c47a04,
  0x407d66c902413cf9c7fa4efd9fd10d1c3de877ea13eb97f9f78b43776cd5e933ea77ebafecd3fc3ad5d04,
  0xee2cfebbe422502]) Kq
theorem audit2:plan2.Stamped 0 plan2.stop 461773356798182004275346720:=
 pq2_0
def plan5:Page:=⟨88021,28892,437750,6,6,35638921,1256,46683,3495,30,6,3875,3175,14671⟩
private theorem pq5_0:plan5.Stamped 0 14671 470929731693332654064261048:=
 Page.Stamped.run18 (angleRows [
  0x66a7bd2efd527d747fb6c690345e4bdf7ad1fb07fb3afd4e4d61c0ded55ef7b19fb44fb6bfc0ebd77bad65a49ef5ec93ef6d7f717f331f59783ffdcd60d2d279ebdedb7eba2f97916a3ceff05,
  0x3355e8e7ea17eb3bf89f5344612f540fd5efd7b7d967ed716a8001dc04abd5b9f7b38fb62fc4ea983b8602de57bd685f7b86f94cead3beff04,
  0x3148f9c0fc6ba98985bd41ff4c3f561fbefa0203bb592bd33fdeb8bec73f838154ee61a2bd7b01fb2ffb5af954ef23a5ff04,
  0x12b9f787310ab9a79dffa37fa8cfdbdca908003bb6b695ea4feb47ec33f9b775f03]) Kq
theorem audit5:plan5.Stamped 0 plan5.stop 470929731693332654064261048:=
 pq5_0
def plan6:Page:=⟨88021,28892,433500,7,7,35633921,1256,46683,3495,32,9,3575,2935,14671⟩
private theorem pq6_0:plan6.Stamped 0 14671 466263767976031259337186963:=
 Page.Stamped.run18 (angleRows [
  0xcf4f47d287d5a7f11ec87a6bd427f4d3f579f615ffdc827b815fa1ea2efa78fabffb02fb41fe2eadc8003b8d2a903ef57ff5f7f669f6cffa1debc7731a2af7afafb2cfb5afb84f990f703caff05,
  0xde583e7bbf3c6f92a69387f463f535fbf7ab9d35bd3f1f4a5f551f5f5fd1bc428800775a5431f4cbf55ff5ebf66ffd1d338f7635bcf7ab9faf5fb2efb62f990f74bbaff05,
  0xc8dfcdafe4bdb24a3ccd7d06fd3efee7e9072ee29dafa38fa93fae9fe73e0143b8caa5bfaa5faecfb2ff94cd5aba1ff04,
  0x39005bcb7fe13d6034ee5e797e977f6773632000eec28a3ea13eb6ff96f774d04,
  0xe004620601]) Kq
theorem audit6:plan6.Stamped 0 plan6.stop 466263767976031259337186963:=
 pq6_0
def plan14:Page:=⟨88021,28892,323000,15,15,35593921,1256,46683,3495,42,5,2892,1187,14671⟩
private theorem pq14_0:plan14.Stamped 0 14671 299678837772006400470597120:=
 Page.Stamped.run18 (angleRows [
  0x63d7ff2787992be5dd4226c5aaf7f4b7871ad0f3d54dfc986960696f3d7ad8fd6cc4c982c9555abf7ccd38c43411e5ebdf13662b77002dede57af7bcde4efb869a11ede7af5e3d2a36e27ffb9602d147a7bd78ece6c396ffddac58b2229e5eadd3e4b472ae87ffbb06580b692a7abd212414757ffdd6b1a6b2d34b4a4f3d7949568bb3ff0d,
  0x379ccc461ac49edfc71a007182f247ffcb188409e7a8dfeabe894342aa91fb7b2327732c89e529f5f4b4335000eecb1694bd7b13fc6d712fbb4d344a7abd987c80627db8fff71ad684795ebde3a3938e0bffbb0d6067bead52f321fa94d42d391ffeed61acb2d6ade2f3d793536b39dff0b,
  0xbe38aa989b4646f7849a5f06e5b106b4bd99f550b162af7f2b9469d6b2de5eaadfe2c48d7b9acb52f55bbf1b136b66dffdcd34279ebde302eccd4bffbb5834be6494f7bd211ea26d3ffdc306814f3d78c8eaeb7cff0a,
  0xc7d9f00a6a9b6c82193ddcc601ce68f7c87a2860003badbdbcf7fab34d7b8692a5cfa29206ac03ffb813facb49ea98fa413cdcc9fffba147eb0d23cb37e90d0d3b47ff09,
  0x7228098fcad40ced1a3bfe1bdd89e1415c3599fffb9ade7bc404d9c7597ff76368578809bb2edff08,
  0x2]) Kq
theorem audit14:plan14.Stamped 0 plan14.stop 299678837772006400470597120:=
 pq14_0
def plan18:Page:=⟨88021,28892,482800,19,20,35568921,1256,46683,3495,64,6,3420,1404,14671⟩
private theorem pq18_0:plan18.Stamped 0 14671 414244930682227238262859680:=
 Page.Stamped.run18 (angleRows [
  0x1a5bedf04b58af662f106593dd282151ad15725823069a255f5af21e6008f2be663240001dcd6b2129eb13383aee6b5ad04a79e8d4aef351ffeec582d6f6a4f54747d6db37ff735acd359ad254f3c8a8861bc7ff76b035acb26914a791124ab87ff0b,
  0xc5320082576001582dd6020b66adef9308b16d5a9faaa81c735ad45edcb788c003bb2c2d4abe86126ddc016a53de282ac6cafffb9acd237f212aa8ecfd0347ffeed60d6b2d129e8e50edb5eff0a,
  0xba02c6ed390616c0dcf0965a5f9c7620dd85a5fc28b1eeed6227a1f20e2b23ffb808f834fb168a7bc8871a97bfff70cd62d6f1e8c0d1231eff08,
  0x2067201b9aa05930c000eecb4e4e1021ee04f0a107c4d7ffdd99ac5078ad92b1ff07,
  0x4002100007f8009a0000ff05]) Kq
theorem audit18:plan18.Stamped 0 plan18.stop 414244930682227238262859680:=
 pq18_0
def plan46:Page:=⟨75000,24618,420070,1,1,38010560,1256,46683,3495,17,8,3660,3000,12501⟩
private theorem pq46_0:plan46.Stamped 0 12501 246239459650156172427655680:=
 Page.Stamped.run18 (angleRows [
  0xf2e1f3e1f4dbf5c7fd3bd324079b8fa1ffa83fae2fb3affaf11680a7d6f1d6fbd427d6bfd927db4fef7a6e4e1bd518fd3f7d63fd86fda6fdc3fe57b8eaeeda377e48be5ffe737e843e933ea0beaf3ebefecdbedb3ee73efbe3d205,
  0x349b7cdffd22fd62ff3af368ed4cafd00fd357d67fd967f7df7eb2ee6f1bdfa19fa72fac8fb18fb61fe2f41d1dd8d3de9dfeb07ec1fed23ee0bf3bdb6f04,
  0x260fe857ea83f90f8d357031f579dffa4efab8fb1bfee7ee57ddc28be9e83be99feaf7ec3fed6bfa3ce7303,
  0x8ae4e027117f1b6fa4efdc5d98dc003b855f8cefa723e91beb07f99f966703]) Kq
theorem audit46:plan46.Stamped 0 plan46.stop 246239459650156172427655680:=
 pq46_0
def plan49:Page:=⟨75000,24618,380236,4,4,37995560,1256,46683,3495,22,6,3550,2905,12501⟩
private theorem pq49_0:plan49.Stamped 0 12501 210530481561655859230354680:=
 Page.Stamped.run18 (angleRows [
  0xd26d7e85be9d3eb3ff91f6e4a06bf45ef4b5f549f5d7f65dfd1cf311a27bd3ffd5efd7c7d987db1fe8772ce001dc589eaf595f7b2efb5cfb85fbef25d3b9ac2d55eb04fb2ffb57fb7cfb9df9dd32cbd4ff05,
  0x68c07cf47d26fd57ff0beba90c9ea3dfa8cfad7fb1dff0e5940003bb5a544ff7aaafae8fb23fb59fd4ed1e7b98d157ac2faf6fb27fb55fb80f9bd0d03c6ff04,
  0x48d7dc9ce6285361f43df511fbb7a49bb9a5e877e9c3eb03ec2ffeb8d54ec20fd6d4f7a9efaddfb19fb51f9b50963afff04,
  0xf486f9039bde793e967f6472f30000ee01bedb1e9c7eb27f8e7675503]) Kq
theorem audit49:plan49.Stamped 0 plan49.stop 210530481561655859230354680:=
 pq49_0
def plan52:Page:=⟨75000,24618,369372,7,7,37980560,1256,46683,3495,27,9,2860,2352,12501⟩
private theorem pq52_0:plan52.Stamped 0 12501 194673502833152933754626112:=
 Page.Stamped.run18 (angleRows [
  0x1e607e85bf52f28281e6b7e89bea6ff84f693937a717e8b3ea43ebbffa2f904d70af45bf50bf5b3f64fff1d4a900077087f4aa2cfa7bfac6fb0dfb4ffe2ee9f8003b9b5a51c7deaf7ebf3ece3edbbf43c77b06,
  0xd29ff3dbfa1b8993898afa09fa84fdefd78d9ca6abe857e9f7eb7ff9d7894b776b79bdfa1afa74facbfb1cffce919c003b9b15e9dbeb07ec23ed2bf93b76705,
  0x5cfa958d44845fe6fff31efb236964f9e9fa6afdc9d48dddc5e7efe9a3eb3ff9778143000eec3de9b3eb0fec57faffa05505,
  0x6dde3020d7f98afc73b7c8dc93af9c5fa4dfd9dd0ce5ddb27bfe96feb0ff9277a4304,
  0x600c04001dcdeba02bdc27fd86878e2682ff03]) Kq
theorem audit52:plan52.Stamped 0 plan52.stop 194673502833152933754626112:=
 pq52_0
def plan58:Page:=⟨75000,24618,318674,13,13,37950560,1256,46683,3495,31,5,2580,2116,12501⟩
private theorem pq58_0:plan58.Stamped 0 12501 181056282566827899478945680:=
 Page.Stamped.run18 (angleRows [
  0x31f43def505fb2b871b2693d4eff567f5d9fcdaaa2ac5a55543f5817d987e770296001bad65adede795ffd625f7b5dfbee79d3b8d1a5a957af7b60fbc987965d97ff71ad602d27b7af5eb96f9512ea3c1ff06,
  0xde65bf006671b1bcf7a63fd61be09d8290efd539f5b3fd9a4203b99693d7ac2fbd91fe96f297dc0129ef7acbbed57e483540e63ffbb0c0b254bd7e675f7b79f96d26cbaeff06,
  0x7b8d8dc2593de903f496e02375897bd427d627f967479dccb52f7bd71fd8afc8e69b1b87ff76b6b2d1e7abfbeb4df941110b93ff05,
  0x1bd82bfa16d2f431f9c3620f800770b7a88fef559ff59524f75b015ead7fb0af900c56b67ff04,
  0x1697db707776d5e7aff24ea429eed896f9b4a7cf8e4b760f03ff04]) Kq
theorem audit58:plan58.Stamped 0 plan58.stop 181056282566827899478945680:=
 pq58_0
def plan60:Page:=⟨75000,24618,275218,15,16,37935560,1256,46683,3495,36,4,2108,1730,12501⟩
private theorem pq60_0:plan60.Stamped 0 12501 139531716090027913630946944:=
 Page.Stamped.run18 (angleRows [
  0x30bde8c6a1eda157f6af461965a95417db9889620c7e86ad4f3d5fdf91a4a2b71acb424bcf7af37038e66805a8f2605f3de433830e2fffb8db596b42253cf3de494ba8e83ffb8d6b01a05a251e9e91d568bb0ff08,
  0x5be8b758346181ebfaa5133169554fff060450ed62d14f5ececfcb3ba65968a5560df478537db47ff7600213dbd57bc727c65c37ff732cd35ad68493cf371f9515aa39cff07,
  0x6988bc21234af9234509b164f3df9af120000ee0d127af7d0cccdfbac2c48f3d7bc686c81b07ff76b6996168955e8f114d381ff06,
  0x2300b14fb5c0ed657c4d9b051dc68a46ff765bc55dcb0b5555a1f1897aa64fffddac6b2d15578c9010b59ff06,
  0x10eae608eb47c0192c53bb5927bc4042e5657ff704bf5b5ac9578e0f75b1bff05,
  0x661d3005ee88ffbdb120edc1c1bffdc13fdb36098e912e67ff05]) Kq
theorem audit60:plan60.Stamped 0 plan60.stop 139531716090027913630946944:=
 pq60_0
def plan81:Page:=⟨52000,17068,278695,2,2,40352200,1256,46683,3495,14,6,2160,1768,8667⟩
private theorem pq81_0:plan81.Stamped 0 8667 32076818268733494707742720:=
 Page.Stamped.run18 (angleRows [
  0x2bcec7d2afd667f38f28762f3c3f499f567f627fda3d7a5bb54ef7d1efd4cfd787da0ff9780beee878fbdbcebfdea03eb47ec73ed87f83cc7e776c537c79fcb37cdf7d04fd257d42fdebfbecffedebf43d4b505,
  0x6bfcbffd127ec2e9e6664c7e6dfe8e7eadbf94f8c4634abfde8dbea8bec1bfb07aa4d772cb37de8afea2beb97ece3fe3bd65776c9e8a3e9efeb2fec5fed73f8bca6905,
  0xf27ff3e3fa779c13a990fa1afa9efe33e08d9c79acfa1ffa8efaf8feade9535dd9a70fe893ea0beb77ecc7ff3ba6304,
  0x1e1f365f9bb8d91bb7965f9f6fa82fe0bdd8f9dcc67fe84bea0bebb3fa6f9f4f03,
  0x1]) Kq
theorem audit81:plan81.Stamped 0 plan81.stop 32076818268733494707742720:=
 pq81_0
def plan84:Page:=⟨52000,17068,261119,5,5,40337200,1256,46683,3495,17,6,1980,1626,8667⟩
private theorem pq84_0:plan84.Stamped 0 8667 28666572102409530554940816:=
 Page.Stamped.run18 (angleRows [
  0x877cd17d19febee78665e703e8e3eaaff8b7743a65399f469f531f5edfd33cb25369ef459f50bf5b5f653ff1d62abb83def4e9f585f617f69dfc9de2e8007766950f998f89bbeacfebd7eccfedb3f4bc79006,
  0x636be5dbe83ff51f2a356bcd07d0efd4b7f07ed678c79b3fa1efa86fae8fe85e4131dd8f7a1afa76facefb20ffcea164003b9b55e9bfeaf3ec1bed2bf9bb96705,
  0x54fd8ccd624f287f3cdfa138a93b797dfa00fa7ffdedd80e9dcc93fde81be9cbeb67f9c78953000eedb7a84fe9bbeb1bec67fb27a46505,
  0xf4a71183a423e6d7f2fefd247255be77fe993f71753397766637e7efe99beb3bf977835104,
  0x49402770a7f4cb0c0d77123f78707cfdeb0ff03]) Kq
theorem audit84:plan84.Stamped 0 plan84.stop 28666572102409530554940816:=
 pq84_0
def plan88:Page:=⟨52000,17068,253587,9,9,40317200,1256,46683,3495,19,6,1770,1454,8667⟩
private theorem pq88_0:plan88.Stamped 0 8667 30144659474734578524614320:=
 Page.Stamped.run18 (angleRows [
  0x34a7fce9fd2a7ecee7c6ecbcf27d28fd5d7f1bee27a6a9eefa4dfaa8fafefe9be4531dcd53e9f491f533f5cff65ffe1d43200077593def519f5a7f62df6a7fb9dc368006ec625ea33eb2bec17ecf7edc3f33c47806,
  0x3cbf7e29d963004be926f9b0fa37fd71cbd102abf393f475f54ffc37b42239bd3aff473f531f5e3fd13c5a88007734f7a36fa8afadbfb26ff4e919bb9857a89facffb11fb4ff95cdd7bb5ff06,
  0x128bf7f3558a1311f42ffa838f12b84cfef441f527fbfbaf1ebb9bc6fbe893ea1beb8ff9d78554000eeccbdea13eb53ec7ffe3a05905,
  0x114cc0840fee3e851305ff795df9f3fd09c2cddcde62be817e9f3f76f523f000eedb5e86fe9f3eb6bf98f7f5505,
  0x258045afd88cae24ee259f397f9977a95bbb3c7bfe993f6b7403404]) Kq
theorem audit88:plan88.Stamped 0 plan88.stop 30144659474734578524614320:=
 pq88_0
def plan90:Page:=⟨52000,17068,251076,11,11,40307200,1256,46683,3495,19,3,2208,908,8667⟩
private theorem pq90_0:plan90.Stamped 0 8667 30379256717594862705450192:=
 Page.Stamped.run18 (angleRows [
  0xd57bd43fecce1a4eb09ebd4afd68ff668072c2d55ef5a9f60ffb5b21f8d11e4e9f5ec0fecbff337e4c196895ebd651f69ff81c9233bb59644aaf5917ded9fee3a254ee35a6ad4aaf59f7def2618d975fffddad65ad2279eaf7bde4c3cacee7ffbb0192b5f5adede3cf57ae07ef352893783ffdd61a6b2d08a55eaf79291a8bc9ff0a,
  0x69e77ff1e6961e68bde97bf54ef1256b25ef7ab4ff4cb0bccb4f57abbfaf2fe0d54f5c6b51ea8dfabc3ec7ff4b744f771a6927bd5dff7b42fc4e293fb83428f7976fdef6bbf271c1e739ffdc68abfb2d14af5ef7b73f9690ed3aaffeecd6b02d479eaf7b86f94528b3b5ff09,
  0xd5efd65f0e07bd177e80d9e40627a937ea4fffb153272c557a9ffadafe8d14efb812af7adbfb0df8fcad6368ffee35a279ef7b09fb34f934df2b81ffee635ad155ef7b54f914fafb95ff07,
  0x32501026ad3618090bcfa7e4ed4a38ee5abde9b3f5aefa2eee347af4fff57df1e14f9667ffdc177c35a9ef7afcf918e7735bff06]) Kq
theorem audit90:plan90.Stamped 0 plan90.stop 30379256717594862705450192:=
 pq90_0
def plan92:Page:=⟨52000,17068,220947,13,14,40292200,1256,46683,3495,22,3,1896,779,8667⟩
private theorem pq92_0:plan92.Stamped 0 8667 24738858590642214890027940:=
 Page.Stamped.run18 (angleRows [
  0x65bc7f7efa3368130d1792a7d49ff96106699157bd66ff16645acd0a5ef7afbfd4d48d1acb4555ebdbef95b61c3b162279ebdecf7f038040000eed6b2d11e7abded57ee39059eed616425579967de914ced39effee0d342255e7ad7fe914fabba9ffeed6b0d35b515557bde4b4728ecbffbb01acb5a6f6a3cabd793d3a93bbff0b,
  0x3434df8072c8cb6a39ff668d643ed64f231fbfe5e4521a554f9f56dfd190999ad14f7ab7fbed68a66ee6b5ab79ebd72fda1b121f71ad0a7abdecc7e3e2ac4de3ffbb0588aaac13eb4bf91cd2f38affee186c91e7abded87e474534e63ffb8c0d3423caf5e8ecfcc3a5ff0a,
  0xa2d63014de71f14061bd99afb1fe8f201a57be96db230345ebdfcb0f1e000eeb16aaf7ad4fe0cdd0fb9ad6a57bd601f1d17296adffdd06df624be8497af7b24f9690f236fffeeb6b2c13dbde63ff792502fb83ff09,
  0x55d2e0337b097b42d6ac2199c35d96af7ce9af074003b9917bd3f7fc5f275ddad13def78a8afa327ffeec1915ef78a4c35b4aff08,
  0x124b60203df111f3d2b19177085f6407e2a20ac7723ffb808fb163f6c605d6ef0b7ff76c5efc867d0c0fd01654ff07]) Kq
theorem audit92:plan92.Stamped 0 plan92.stop 24738858590642214890027940:=
 pq92_0
def plan96:Page:=⟨52000,17068,268445,21,24,40242200,1256,46683,3495,40,5,1502,1422,8667⟩
private theorem pq96_0:plan96.Stamped 0 8667 27586363219301002947339960:=
 Page.Stamped.run18 (angleRows [
  0x1f27e811ab237c82985ec73a144407aa68ff8b8c84003b816bcf7bf16466ddc87cfa2d4f55a3f7918e74350ffee66b346f6a7af78f4eb0371ff07,
  0xd13ac099616f40416a78ff1967e1c77588f7bfd5be49ddad3555eaefe342b62c83ffb8c6b22af78acc73b4fff06,
  0xa936409aaf377425dd92f8ab3c0c774d2bd2efc524bf56d7ff7663594a27e8c0bb831eff05,
  0x7f31809cd5b2e9067734bc2a2c88b38fff76d81e87093e2d8ff05,
  0x14cb202000ee2afdc619eec2cfcd68948f10e6dff04,
  0x3a004047b81c9435cddff04]) Kq
theorem audit96:plan96.Stamped 0 plan96.stop 27586363219301002947339960:=
 pq96_0
def plan112:Page:=⟨37000,12145,185796,5,6,43617495,1256,46683,3495,12,6,1407,1155,6167⟩
private theorem pq112_0:plan112.Stamped 0 6167 5402226948981536164160544:=
 Page.Stamped.run18 (angleRows [
  0xc0f998fcd5ca8898d2f984fa33fdb1da0d5bcb77d02fd4bff1df1c74e158f9defa60fadbfe97e9921dc79bcfa32faa4fb0efed7edd45dc0c7c393e52fe703e897e9f7eb77ecdfffbc48b06,
  0x87f96afc93c5888547cb0fd0bfec5eba64150f9edfa84fe21e1cd1c93ff9c8fa4efacefe85e8525dd86ebe8bbea7bec23fb3fb44f05,
  0x102c9404f26df88f7f8bbc9d7cfcfeafea24eee931f9d3fa70fe05dfcf1dc1a7da70be91feb1ff9df9d4f05,
  0x1217f8087dfdf7dca24e90ff9d7fd2fd0ca1dc45fde71fe993f7c7783f04,
  0x11202ee5adff0a000ee233ec8e992503]) Kq
theorem audit112:plan112.Stamped 0 plan112.stop 5402226948981536164160544:=
 pq112_0
def plan115:Page:=⟨37000,12145,178650,11,12,43587495,1256,46683,3495,14,2,1826,748,6167⟩
private theorem pq115_0:plan115.Stamped 0 6167 5583576626422380244996612:=
 Page.Stamped.run18 (angleRows [
  0x1a57a44fd19b44896257bd54ff7634546b25254faf5dffb5a61d8d04f2f7af8fb336f340684797abfbeb47fbee210c003b834113cbdebdb27da736a5dd6585ad453cf7af7918d0bbabffeeb19ac212795eaf71bf2824d376dffddad60340892f2bd7919288bc0ff09,
  0x655047e58d4a3a349e903eff57f1396155ef5a7fc59c16bb16295ef7be96c25fdc69a255574fdef1e95226fdffbb2c1694bcbc3ebde4438bae53ffbb5835ad11e57af790d0cc3a5ff07,
  0x14eed782ad7b0c66f1032debdf4c6dc1d775ac97af567fd5909b775887abdebdbe362c56d43ffbb358d12bd7b29f8fcd91b72ff06,
  0x1c6a9ce0cee01fe1abe343e9c5a33aee01be16fedb18175c0c39ffdc247c38bec8b90f11672ff05]) Kq
theorem audit115:plan115.Stamped 0 plan115.stop 5583576626422380244996612:=
 pq115_0
def plan116:Page:=⟨37000,12145,157213,13,16,43567495,1256,46683,3495,15,2,1258,517,6167⟩
private theorem pq116_0:plan116.Stamped 0 6167 4601910179638614663291866:=
 Page.Stamped.run18 (angleRows [
  0x162a8aff39eb81f343d7bfb5ea3865aa499f55dff26446a012bd7aecfd6d14b065a29ebdef99b096358b44f2f7bdf0b76347735a6893cae3f9957deeb8851000ee6b59688aabd7bda72e99dc00122aaf5ef1a9897747ffdd6058b56a54f79b4fd26a41575bffdc32c6832295e7abc86914ddb7ff7586996596847b7957a941528bbdff0c,
  0x34f78f1e07026fad5401f9374b96ac554b9ffd6e909a17af7ecc407806fd344f271fab63f73374735a12f2a8fac0ff3b553d000ee1a0a79ef592fe36dc91dd962d153debde382d3ee07ffb9962d6f6a79ebd6b1f271edb723ffb86b1a597eb4953deadafe584db0e7bffbada601644aaaf78fd1aaba9ff0b,
  0x23f4fbae028c7b55828306f1cffc459c875ad2f471f9fb60920d1209fafe97e12bb2cb79ea8dfbf164e6e001dcd34557bd797ea6928bdd808f2f7ac5fe3832cad93ffbb30b4f8147af5ecdbe4d42c0de7ffbac6b2cb51e7af78fd04e38bff0a,
  0x494a28086f59ee785b27be79283827be59d4424ee6257a67ffab90b3bb5ad4f5ef15107562dffdccb45e7aadfa3430dccf3ffb0c1697ab0bf8cced335aff09,
  0x139420468b589067656f30d070007712f8bf3f10f700bf4d5521fc6a57a23657ff70407c5d7db0a8e0cbbaf7ff07]) Kq
theorem audit116:plan116.Stamped 0 plan116.stop 4601910179638614663291866:=
 pq116_0
end Iris71.Geo.Radial.Sextic.Grid
end
section
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 6500000
set_option maxRecDepth 34000
namespace Iris71.Geo.Radial.Sextic.Catalog
open Atlas71.Physical.Mixed.Numeric
open Iris71.Geo.Radial.Quintic (drift depthTail)
theorem tail88021:depthTail 88021 28892=443663901883923216 :=Kq
open Iris71.Geo.Radial.Quintic (DriftSums)
private theorem na0o:DriftSums 37000 12145 1930319433 6 6001 6167 26895848189142174214356942 41665636123205151541440243972:=
 DriftSums.extend (DriftSums.zero 37000 12145 1930319433 6 6001) 6167 26895848189142174214356942 41665636123205151541440243972 Kq Kq
private theorem naI0:DriftSums 52000 17068 1977094433 6 3001 8667 107620201538471097557366412 234502671319911861717800741952:=
 DriftSums.extend (DriftSums.zero 52000 17068 1977094433 6 3001) 8667 107620201538471097557366412 234502671319911861717800741952 Kq Kq
private theorem naG9:DriftSums 75000 24618 2019925433 6 901 12501 476728141368039170614984878 1499878373679096069055438483812:=
 DriftSums.extend (DriftSums.zero 75000 24618 2019925433 6 901) 12501 476728141368039170614984878 1499878373679096069055438483812 Kq Kq
private theorem nav1:DriftSums 88021 28892 2091702233 6 1 14671 937861245554259506382045984 3465819887780366809391798131248:=
 DriftSums.extend (DriftSums.zero 88021 28892 2091702233 6 1) 14671 937861245554259506382045984 3465819887780366809391798131248 Kq Kq
theorem drift0:drift 88021 28892 2091702233 493000 6 1 1 14671=458899774170469569836956871980752:=DriftSums.close nav1 Kq
def b0:Book:=⟨Grid.plan0,naa6,4817,2091702233,1,900,1165,883,0,760,458899774170469569836956871980752,443663901883923216,542722880476508436098692800⟩
theorem c0:b0.Checked:=⟨naa7,Grid.audit0.audit,drift0,tail88021,by decide+kernel⟩
theorem drift1:drift 88021 28892 2091702233 471750 6 1 2 14671=435504402814661188516946596689504:=DriftSums.close nav1 Kq
def b1:Book:=⟨Grid.plan1,naa6,4817,2091702233,1,900,1165,883,0,760,435504402814661188516946596689504,443663901883923216,501796879860875059200810208⟩
theorem c1:b1.Checked:=⟨naa7,Grid.audit1.audit,drift1,tail88021,by decide+kernel⟩
theorem drift2:drift 88021 28892 2091702233 450500 6 1 3 14671=412109031458852807196936321398256:=DriftSums.close nav1 Kq
def b2:Book:=⟨Grid.plan2,naa6,4817,2091702233,1,900,1165,883,0,760,412109031458852807196936321398256,443663901883923216,461773356798182004275346720⟩
theorem c2:b2.Checked:=⟨naa7,Grid.audit2.audit,drift2,tail88021,by decide+kernel⟩
theorem drift3:drift 88021 28892 2091702233 446250 6 1 4 14671=404657301277466837485420827835008:=DriftSums.close nav1 Kq
def b3:Book:=⟨Grid.plan3,naa6,4817,2091702233,1,900,1165,883,0,760,404657301277466837485420827835008,443663901883923216,450583819023665893320985800⟩
theorem c3:b3.Checked:=⟨naa7,Grid.audit3.audit,drift3,tail88021,by decide+kernel⟩
theorem drift4:drift 88021 28892 2091702233 442000 6 1 5 14671=397205571096080867773905334271760:=DriftSums.close nav1 Kq
def b4:Book:=⟨Grid.plan4,naa6,4817,2091702233,1,900,1165,883,0,760,397205571096080867773905334271760,443663901883923216,463119579254406839218520784⟩
theorem c4:b4.Checked:=⟨naa7,Grid.audit4.audit,drift4,tail88021,by decide+kernel⟩
theorem drift5:drift 88021 28892 2091702233 437750 6 1 6 14671=389753840914694898062389840708512:=DriftSums.close nav1 Kq
def b5:Book:=⟨Grid.plan5,naa6,4817,2091702233,1,900,1165,883,0,760,389753840914694898062389840708512,443663901883923216,470929731693332654064261048⟩
theorem c5:b5.Checked:=⟨naa7,Grid.audit5.audit,drift5,tail88021,by decide+kernel⟩
theorem drift6:drift 88021 28892 2091702233 433500 6 1 7 14671=382302110733308928350874347145264:=DriftSums.close nav1 Kq
def b6:Book:=⟨Grid.plan6,naa6,4817,2091702233,1,900,1165,883,0,760,382302110733308928350874347145264,443663901883923216,466263767976031259337186963⟩
theorem c6:b6.Checked:=⟨naa7,Grid.audit6.audit,drift6,tail88021,by decide+kernel⟩
theorem drift7:drift 88021 28892 2091702233 431375 6 1 8 14671=376843335698725760090420701298016:=DriftSums.close nav1 Kq
def b7:Book:=⟨Grid.plan7,naa6,4817,2091702233,1,900,1165,883,0,760,376843335698725760090420701298016,443663901883923216,444775354712670829445699454⟩
theorem c7:b7.Checked:=⟨naa7,Grid.audit7.audit,drift7,tail88021,by decide+kernel⟩
theorem drift8:drift 88021 28892 2091702233 429250 6 1 9 14671=371384560664142591829967055450768:=DriftSums.close nav1 Kq
def b8:Book:=⟨Grid.plan8,naa6,4817,2091702233,1,900,1165,883,0,760,371384560664142591829967055450768,443663901883923216,475218686664671497159828752⟩
theorem c8:b8.Checked:=⟨naa7,Grid.audit8.audit,drift8,tail88021,by decide+kernel⟩
theorem drift9:drift 88021 28892 2091702233 427125 6 1 10 14671=365925785629559423569513409603520:=DriftSums.close nav1 Kq
def b9:Book:=⟨Grid.plan9,naa6,4817,2091702233,1,900,1165,883,0,760,365925785629559423569513409603520,443663901883923216,446393191745073082594480544⟩
theorem c9:b9.Checked:=⟨naa7,Grid.audit9.audit,drift9,tail88021,by decide+kernel⟩
theorem drift10:drift 88021 28892 2091702233 425000 6 1 11 14671=360467010594976255309059763756272:=DriftSums.close nav1 Kq
def b10:Book:=⟨Grid.plan10,naa6,4817,2091702233,1,900,1165,883,0,760,360467010594976255309059763756272,443663901883923216,494049300667392076010197184⟩
theorem c10:b10.Checked:=⟨naa7,Grid.audit10.audit,drift10,tail88021,by decide+kernel⟩
theorem drift11:drift 88021 28892 2091702233 399500 6 1 12 14671=333085728945562271086925793033024:=DriftSums.close nav1 Kq
def b11:Book:=⟨Grid.plan11,naa6,4817,2091702233,1,900,1165,883,0,760,333085728945562271086925793033024,443663901883923216,462772073771289293734647600⟩
theorem c11:b11.Checked:=⟨naa7,Grid.audit11.audit,drift11,tail88021,by decide+kernel⟩
theorem drift12:drift 88021 28892 2091702233 374000 6 1 13 14671=305704447296148286864791822309776:=DriftSums.close nav1 Kq
def b12:Book:=⟨Grid.plan12,naa6,4817,2091702233,1,900,1165,883,0,760,305704447296148286864791822309776,443663901883923216,406276945766675847833329720⟩
theorem c12:b12.Checked:=⟨naa7,Grid.audit12.audit,drift12,tail88021,by decide+kernel⟩
theorem drift13:drift 88021 28892 2091702233 348500 6 1 14 14671=278323165646734302642657851586528:=DriftSums.close nav1 Kq
def b13:Book:=⟨Grid.plan13,naa6,4817,2091702233,1,900,1165,883,0,760,278323165646734302642657851586528,443663901883923216,352969542227136883197972096⟩
theorem c13:b13.Checked:=⟨naa7,Grid.audit13.audit,drift13,tail88021,by decide+kernel⟩
theorem drift14:drift 88021 28892 2091702233 323000 6 1 15 14671=250941883997320318420523880863280:=DriftSums.close nav1 Kq
def b14:Book:=⟨Grid.plan14,naa6,4817,2091702233,1,900,1165,883,0,760,250941883997320318420523880863280,443663901883923216,299678837772006400470597120⟩
theorem c14:b14.Checked:=⟨naa7,Grid.audit14.audit,drift14,tail88021,by decide+kernel⟩
theorem drift15:drift 88021 28892 2091702233 314500 6 1 16 14671=239504243522328745806884691868032:=DriftSums.close nav1 Kq
def b15:Book:=⟨Grid.plan15,naa6,4817,2091702233,1,900,1165,883,0,760,239504243522328745806884691868032,443663901883923216,302500087437095132143237800⟩
theorem c15:b15.Checked:=⟨naa7,Grid.audit15.audit,drift15,tail88021,by decide+kernel⟩
theorem drift16:drift 88021 28892 2091702233 345600 6 1 17 14671=265205908371285849645974523839184:=DriftSums.close nav1 Kq
def b16:Book:=⟨Grid.plan16,naa6,4817,2091702233,1,900,1165,883,0,760,265205908371285849645974523839184,443663901883923216,344260816679184346791704064⟩
theorem c16:b16.Checked:=⟨naa7,Grid.audit16.audit,drift16,tail88021,by decide+kernel⟩
theorem drift17:drift 88021 28892 2091702233 458500 6 1 18 14671=367624623106581381107115717301536:=DriftSums.close nav1 Kq
def b17:Book:=⟨Grid.plan17,naa6,4817,2091702233,1,900,1165,883,0,760,367624623106581381107115717301536,443663901883923216,545252570979362316874727424⟩
theorem c17:b17.Checked:=⟨naa7,Grid.audit17.audit,drift17,tail88021,by decide+kernel⟩
theorem drift18:drift 88021 28892 2091702233 482800 6 1 19 14671=386948831485769520302807636581488:=DriftSums.close nav1 Kq
def b18:Book:=⟨Grid.plan18,naa6,4817,2091702233,1,900,1165,883,0,760,386948831485769520302807636581488,443663901883923216,414244930682227238262859680⟩
theorem c18:b18.Checked:=⟨naa7,Grid.audit18.audit,drift18,tail88021,by decide+kernel⟩
theorem drift19:drift 88021 28892 2091702233 454400 6 1 21 14671=353381932336467816702773934373392:=DriftSums.close nav1 Kq
def b19:Book:=⟨Grid.plan19,naa6,4817,2091702233,1,900,1165,883,0,760,353381932336467816702773934373392,443663901883923216,434196190338497703891659904⟩
theorem c19:b19.Checked:=⟨naa7,Grid.audit19.audit,drift19,tail88021,by decide+kernel⟩
theorem drift20:drift 88021 28892 2091702233 454400 6 1 23 14671=346450292560907083083990338110896:=DriftSums.close nav1 Kq
def b20:Book:=⟨Grid.plan20,naa6,4817,2091702233,1,900,1165,883,0,760,346450292560907083083990338110896,443663901883923216,438020492549306769366974880⟩
theorem c20:b20.Checked:=⟨naa7,Grid.audit20.audit,drift20,tail88021,by decide+kernel⟩
theorem row1:Row 1165 1256 883 0 760 1 900 1 24:=
 (Row.extend 10 (Row.extend 5 (Row.extend 2 (Row.extend 1 (Row.single c0) (Row.single c1)) (Row.extend 3 (Row.single c2) (Row.extend 4 (Row.single c3) (Row.single c4)))) (Row.extend 7 (Row.extend 6 (Row.single c5) (Row.single c6)) (Row.extend 8 (Row.single c7) (Row.extend 9 (Row.single c8) (Row.single c9))))) (Row.extend 15 (Row.extend 12 (Row.extend 11 (Row.single c10) (Row.single c11)) (Row.extend 13 (Row.single c12) (Row.extend 14 (Row.single c13) (Row.single c14)))) (Row.extend 18 (Row.extend 16 (Row.single c15) (Row.extend 17 (Row.single c16) (Row.single c17))) (Row.extend 20 (Row.single c18) (Row.extend 22 (Row.single c19) (Row.single c20))))))
theorem tail75000:depthTail 75000 24618=233863991549338920 :=Kq
theorem drift46:drift 75000 24618 2019925433 420070 6 901 1 12501=198759311970793118331181259217648:=DriftSums.close naG9 Kq
def b46:Book:=⟨Grid.plan46,nab1,4105,2019925433,901,3000,1165,883,0,810,198759311970793118331181259217648,233863991549338920,246239459650156172427655680⟩
theorem c46:b46.Checked:=⟨nab3,Grid.audit46.audit,drift46,tail75000,by decide+kernel⟩
theorem drift47:drift 75000 24618 2019925433 401964 6 901 2 12501=188627793869504305038970904532768:=DriftSums.close naG9 Kq
def b47:Book:=⟨Grid.plan47,nab1,4105,2019925433,901,3000,1165,883,0,810,188627793869504305038970904532768,233863991549338920,226393669602701032374737088⟩
theorem c47:b47.Checked:=⟨nab3,Grid.audit47.audit,drift47,tail75000,by decide+kernel⟩
theorem drift48:drift 75000 24618 2019925433 383857 6 901 3 12501=178495799040074123707589934863010:=DriftSums.close naG9 Kq
def b48:Book:=⟨Grid.plan48,nab1,4105,2019925433,901,3000,1165,883,0,810,178495799040074123707589934863010,233863991549338920,208428789092529623525803104⟩
theorem c48:b48.Checked:=⟨nab3,Grid.audit48.audit,drift48,tail75000,by decide+kernel⟩
theorem drift49:drift 75000 24618 2019925433 380236 6 901 4 12501=175269688066501357801737636135960:=DriftSums.close naG9 Kq
def b49:Book:=⟨Grid.plan49,nab1,4105,2019925433,901,3000,1165,883,0,810,175269688066501357801737636135960,233863991549338920,210530481561655859230354680⟩
theorem c49:b49.Checked:=⟨nab3,Grid.audit49.audit,drift49,tail75000,by decide+kernel⟩
theorem drift50:drift 75000 24618 2019925433 376615 6 901 5 12501=172043577092928591895885337408910:=DriftSums.close naG9 Kq
def b50:Book:=⟨Grid.plan50,nab1,4105,2019925433,901,3000,1165,883,0,810,172043577092928591895885337408910,233863991549338920,189282245172814710612981216⟩
theorem c50:b50.Checked:=⟨nab3,Grid.audit50.audit,drift50,tail75000,by decide+kernel⟩
theorem drift51:drift 75000 24618 2019925433 372994 6 901 6 12501=168817466119355825990033038681860:=DriftSums.close naG9 Kq
def b51:Book:=⟨Grid.plan51,nab1,4105,2019925433,901,3000,1165,883,0,810,168817466119355825990033038681860,233863991549338920,197722475474324790311110896⟩
theorem c51:b51.Checked:=⟨nab3,Grid.audit51.audit,drift51,tail75000,by decide+kernel⟩
theorem drift52:drift 75000 24618 2019925433 369372 6 901 7 12501=165590878417641692045010124969932:=DriftSums.close naG9 Kq
def b52:Book:=⟨Grid.plan52,nab1,4105,2019925433,901,3000,1165,883,0,810,165590878417641692045010124969932,233863991549338920,194673502833152933754626112⟩
theorem c52:b52.Checked:=⟨nab3,Grid.audit52.audit,drift52,tail75000,by decide+kernel⟩
theorem drift53:drift 75000 24618 2019925433 367561 6 901 8 12501=163227645379945077037970948872062:=DriftSums.close naG9 Kq
def b53:Book:=⟨Grid.plan53,nab1,4105,2019925433,901,3000,1165,883,0,810,163227645379945077037970948872062,233863991549338920,201520613547047516231793798⟩
theorem c53:b53.Checked:=⟨nab3,Grid.audit53.audit,drift53,tail75000,by decide+kernel⟩
theorem drift54:drift 75000 24618 2019925433 365751 6 901 9 12501=160864889070389830070102387759070:=DriftSums.close naG9 Kq
def b54:Book:=⟨Grid.plan54,nab1,4105,2019925433,901,3000,1165,883,0,810,160864889070389830070102387759070,233863991549338920,207315431233330925701079388⟩
theorem c54:b54.Checked:=⟨nab3,Grid.audit54.audit,drift54,tail75000,by decide+kernel⟩
theorem drift55:drift 75000 24618 2019925433 363940 6 901 10 12501=158501656032693215063063211661200:=DriftSums.close naG9 Kq
def b55:Book:=⟨Grid.plan55,nab1,4105,2019925433,901,3000,1165,883,0,810,158501656032693215063063211661200,233863991549338920,197704373270378617025338496⟩
theorem c55:b55.Checked:=⟨nab3,Grid.audit55.audit,drift55,tail75000,by decide+kernel⟩
theorem drift56:drift 75000 24618 2019925433 362130 6 901 11 12501=156138899723137968095194650548208:=DriftSums.close naG9 Kq
def b56:Book:=⟨Grid.plan56,nab1,4105,2019925433,901,3000,1165,883,0,810,156138899723137968095194650548208,233863991549338920,212732695344659369405488800⟩
theorem c56:b56.Checked:=⟨nab3,Grid.audit56.audit,drift56,tail75000,by decide+kernel⟩
theorem drift57:drift 75000 24618 2019925433 340402 6 901 12 12501=144280672293814116927016820635212:=DriftSums.close naG9 Kq
def b57:Book:=⟨Grid.plan57,nab1,4105,2019925433,901,3000,1165,883,0,810,144280672293814116927016820635212,233863991549338920,190481993254636130409035328⟩
theorem c57:b57.Checked:=⟨nab3,Grid.audit57.audit,drift57,tail75000,by decide+kernel⟩
theorem drift58:drift 75000 24618 2019925433 318674 6 901 13 12501=132422444864490265758838990722216:=DriftSums.close naG9 Kq
def b58:Book:=⟨Grid.plan58,nab1,4105,2019925433,901,3000,1165,883,0,810,132422444864490265758838990722216,233863991549338920,181056282566827899478945680⟩
theorem c58:b58.Checked:=⟨nab3,Grid.audit58.audit,drift58,tail75000,by decide+kernel⟩
theorem drift59:drift 75000 24618 2019925433 296946 6 901 14 12501=120564217435166414590661160809220:=DriftSums.close naG9 Kq
def b59:Book:=⟨Grid.plan59,nab1,4105,2019925433,901,3000,1165,883,0,810,120564217435166414590661160809220,233863991549338920,153663958242637036711599936⟩
theorem c59:b59.Checked:=⟨nab3,Grid.audit59.audit,drift59,tail75000,by decide+kernel⟩
theorem drift60:drift 75000 24618 2019925433 275218 6 901 15 12501=108705990005842563422483330896224:=DriftSums.close naG9 Kq
def b60:Book:=⟨Grid.plan60,nab1,4105,2019925433,901,3000,1165,883,0,810,108705990005842563422483330896224,233863991549338920,139531716090027913630946944⟩
theorem c60:b60.Checked:=⟨nab3,Grid.audit60.audit,drift60,tail75000,by decide+kernel⟩
theorem drift61:drift 75000 24618 2019925433 294475 6 901 17 12501=114886587076808701592905217724246:=DriftSums.close naG9 Kq
def b61:Book:=⟨Grid.plan61,nab1,4105,2019925433,901,3000,1165,883,0,810,114886587076808701592905217724246,233863991549338920,148883351686532070031337135⟩
theorem c61:b61.Checked:=⟨nab3,Grid.audit61.audit,drift61,tail75000,by decide+kernel⟩
theorem drift62:drift 75000 24618 2019925433 411380 6 901 19 12501=167618733696081128695539147919212:=DriftSums.close naG9 Kq
def b62:Book:=⟨Grid.plan62,nab1,4105,2019925433,901,3000,1165,883,0,810,167618733696081128695539147919212,233863991549338920,184140693746565196425670140⟩
theorem c62:b62.Checked:=⟨nab3,Grid.audit62.audit,drift62,tail75000,by decide+kernel⟩
theorem drift63:drift 75000 24618 2019925433 387180 6 901 21 12501=153082155927616388628545636903988:=DriftSums.close naG9 Kq
def b63:Book:=⟨Grid.plan63,nab1,4105,2019925433,901,3000,1165,883,0,810,153082155927616388628545636903988,233863991549338920,167417411354794590055819200⟩
theorem c63:b63.Checked:=⟨nab3,Grid.audit63.audit,drift63,tail75000,by decide+kernel⟩
theorem row901:Row 1165 1256 883 0 810 901 3000 1 24:=
 (Row.extend 9 (Row.extend 4 (Row.extend 2 (Row.extend 1 (Row.single c46) (Row.single c47)) (Row.extend 3 (Row.single c48) (Row.single c49))) (Row.extend 6 (Row.extend 5 (Row.single c50) (Row.single c51)) (Row.extend 7 (Row.single c52) (Row.extend 8 (Row.single c53) (Row.single c54))))) (Row.extend 13 (Row.extend 11 (Row.extend 10 (Row.single c55) (Row.single c56)) (Row.extend 12 (Row.single c57) (Row.single c58))) (Row.extend 16 (Row.extend 14 (Row.single c59) (Row.single c60)) (Row.extend 18 (Row.single c61) (Row.extend 20 (Row.single c62) (Row.single c63))))))
theorem tail52000:depthTail 52000 17068=54041066286024870 :=Kq
theorem drift80:drift 52000 17068 1977094433 291249 6 3001 1 8667=31109773406558256830767609386636:=DriftSums.close naI0 Kq
def b80:Book:=⟨Grid.plan80,nab0,2845,1977094433,3001,6000,1165,883,0,860,31109773406558256830767609386636,54041066286024870,39127456048444393311665964⟩
theorem c80:b80.Checked:=⟨nab2,Grid.audit80.audit,drift80,tail52000,by decide+kernel⟩
theorem drift81:drift 52000 17068 1977094433 278695 6 3001 2 8667=29524206725124378810314630708436:=DriftSums.close naI0 Kq
def b81:Book:=⟨Grid.plan81,nab0,2845,1977094433,3001,6000,1165,883,0,860,29524206725124378810314630708436,54041066286024870,32076818268733494707742720⟩
theorem c81:b81.Checked:=⟨nab2,Grid.audit81.audit,drift81,tail52000,by decide+kernel⟩
theorem drift82:drift 52000 17068 1977094433 266141 6 3001 3 8667=27938640043690500789861652030236:=DriftSums.close naI0 Kq
def b82:Book:=⟨Grid.plan82,nab0,2845,1977094433,3001,6000,1165,883,0,860,27938640043690500789861652030236,54041066286024870,32055696288007821397559400⟩
theorem c82:b82.Checked:=⟨nab2,Grid.audit82.audit,drift82,tail52000,by decide+kernel⟩
theorem drift83:drift 52000 17068 1977094433 263630 6 3001 4 8667=27433903046307488002177304227752:=DriftSums.close naI0 Kq
def b83:Book:=⟨Grid.plan83,nab0,2845,1977094433,3001,6000,1165,883,0,860,27433903046307488002177304227752,54041066286024870,31503399264878467124031840⟩
theorem c83:b83.Checked:=⟨nab2,Grid.audit83.audit,drift83,tail52000,by decide+kernel⟩
theorem drift84:drift 52000 17068 1977094433 261119 6 3001 5 8667=26929166048924475214492956425268:=DriftSums.close naI0 Kq
def b84:Book:=⟨Grid.plan84,nab0,2845,1977094433,3001,6000,1165,883,0,860,26929166048924475214492956425268,54041066286024870,28666572102409530554940816⟩
theorem c84:b84.Checked:=⟨nab2,Grid.audit84.audit,drift84,tail52000,by decide+kernel⟩
theorem drift85:drift 52000 17068 1977094433 258609 6 3001 6 8667=26424536671743000897906165989196:=DriftSums.close naI0 Kq
def b85:Book:=⟨Grid.plan85,nab0,2845,1977094433,3001,6000,1165,883,0,860,26424536671743000897906165989196,54041066286024870,31257514622120601655551672⟩
theorem c85:b85.Checked:=⟨nab2,Grid.audit85.audit,drift85,tail52000,by decide+kernel⟩
theorem drift86:drift 52000 17068 1977094433 256098 6 3001 7 8667=25919799674359988110221818186712:=DriftSums.close naI0 Kq
def b86:Book:=⟨Grid.plan86,nab0,2845,1977094433,3001,6000,1165,883,0,860,25919799674359988110221818186712,54041066286024870,31295102828526520915449600⟩
theorem c86:b86.Checked:=⟨nab2,Grid.audit86.audit,drift86,tail52000,by decide+kernel⟩
theorem drift87:drift 52000 17068 1977094433 254843 6 3001 8 8667=25550233650109295021069522597700:=DriftSums.close naI0 Kq
def b87:Book:=⟨Grid.plan87,nab0,2845,1977094433,3001,6000,1165,883,0,860,25550233650109295021069522597700,54041066286024870,29971320329196665576309700⟩
theorem c87:b87.Checked:=⟨nab2,Grid.audit87.audit,drift87,tail52000,by decide+kernel⟩
theorem drift88:drift 52000 17068 1977094433 253587 6 3001 9 8667=25180560005657063460819669642276:=DriftSums.close naI0 Kq
def b88:Book:=⟨Grid.plan88,nab0,2845,1977094433,3001,6000,1165,883,0,860,25180560005657063460819669642276,54041066286024870,30144659474734578524614320⟩
theorem c88:b88.Checked:=⟨nab2,Grid.audit88.audit,drift88,tail52000,by decide+kernel⟩
theorem drift89:drift 52000 17068 1977094433 252332 6 3001 10 8667=24810993981406370371667374053264:=DriftSums.close naI0 Kq
def b89:Book:=⟨Grid.plan89,nab0,2845,1977094433,3001,6000,1165,883,0,860,24810993981406370371667374053264,54041066286024870,31828947391047608256828672⟩
theorem c89:b89.Checked:=⟨nab2,Grid.audit89.audit,drift89,tail52000,by decide+kernel⟩
theorem drift90:drift 52000 17068 1977094433 251076 6 3001 11 8667=24441320336954138811417521097840:=DriftSums.close naI0 Kq
def b90:Book:=⟨Grid.plan90,nab0,2845,1977094433,3001,6000,1165,883,0,860,24441320336954138811417521097840,54041066286024870,30379256717594862705450192⟩
theorem c90:b90.Checked:=⟨nab2,Grid.audit90.audit,drift90,tail52000,by decide+kernel⟩
theorem drift91:drift 52000 17068 1977094433 236012 6 3001 12 8667=22585626949658698336095552725520:=DriftSums.close naI0 Kq
def b91:Book:=⟨Grid.plan91,nab0,2845,1977094433,3001,6000,1165,883,0,860,22585626949658698336095552725520,54041066286024870,27908078744001876227991936⟩
theorem c91:b91.Checked:=⟨nab2,Grid.audit91.audit,drift91,tail52000,by decide+kernel⟩
theorem drift92:drift 52000 17068 1977094433 220947 6 3001 13 8667=20729825942161719389676026986788:=DriftSums.close naI0 Kq
def b92:Book:=⟨Grid.plan92,nab0,2845,1977094433,3001,6000,1165,883,0,860,20729825942161719389676026986788,54041066286024870,24738858590642214890027940⟩
theorem c92:b92.Checked:=⟨nab2,Grid.audit92.audit,drift92,tail52000,by decide+kernel⟩
theorem drift93:drift 52000 17068 1977094433 190818 6 3001 15 8667=17018331547369299967934532875736:=DriftSums.close naI0 Kq
def b93:Book:=⟨Grid.plan93,nab0,2845,1977094433,3001,6000,1165,883,0,860,17018331547369299967934532875736,54041066286024870,19941204110678703852064512⟩
theorem c93:b93.Checked:=⟨nab2,Grid.audit93.audit,drift93,tail52000,by decide+kernel⟩
theorem drift94:drift 52000 17068 1977094433 204170 6 3001 17 8667=17986271135671142339084887724856:=DriftSums.close naI0 Kq
def b94:Book:=⟨Grid.plan94,nab0,2845,1977094433,3001,6000,1165,883,0,860,17986271135671142339084887724856,54041066286024870,24636237943151647853933056⟩
theorem c94:b94.Checked:=⟨nab2,Grid.audit94.audit,drift94,tail52000,by decide+kernel⟩
theorem drift95:drift 52000 17068 1977094433 285223 6 3001 19 8667=26240205988329016485966506032788:=DriftSums.close naI0 Kq
def b95:Book:=⟨Grid.plan95,nab0,2845,1977094433,3001,6000,1165,883,0,860,26240205988329016485966506032788,54041066286024870,28252525746249790937229600⟩
theorem c95:b95.Checked:=⟨nab2,Grid.audit95.audit,drift95,tail52000,by decide+kernel⟩
theorem drift96:drift 52000 17068 1977094433 268445 6 3001 21 8667=23965548904276724687713410888348:=DriftSums.close naI0 Kq
def b96:Book:=⟨Grid.plan96,nab0,2845,1977094433,3001,6000,1165,883,0,860,23965548904276724687713410888348,54041066286024870,27586363219301002947339960⟩
theorem c96:b96.Checked:=⟨nab2,Grid.audit96.audit,drift96,tail52000,by decide+kernel⟩
theorem nz8k:Row 1165 1256 883 0 860 3001 6000 1 24:=
 (Row.extend 8 (Row.extend 4 (Row.extend 2 (Row.extend 1 (Row.single c80) (Row.single c81)) (Row.extend 3 (Row.single c82) (Row.single c83))) (Row.extend 6 (Row.extend 5 (Row.single c84) (Row.single c85)) (Row.extend 7 (Row.single c86) (Row.single c87)))) (Row.extend 12 (Row.extend 10 (Row.extend 9 (Row.single c88) (Row.single c89)) (Row.extend 11 (Row.single c90) (Row.single c91))) (Row.extend 16 (Row.extend 14 (Row.single c92) (Row.single c93)) (Row.extend 18 (Row.single c94) (Row.extend 20 (Row.single c95) (Row.single c96))))))
theorem tail37000:depthTail 37000 12145=13854749722921008 :=Kq
theorem drift110:drift 37000 12145 1930319433 207234 6 6001 1 6167=5532068567505484179596606274456:=DriftSums.close na0o Kq
def b110:Book:=⟨Grid.plan110,naa8,2025,1930319433,6001,11000,1165,883,0,930,5532068567505484179596606274456,13854749722921008,6112851544686724192566834⟩
theorem c110:b110.Checked:=⟨naa9,Grid.audit110.audit,drift110,tail37000,by decide+kernel⟩
theorem drift111:drift 37000 12145 1930319433 189370 6 6001 3 6167=4968269863208238076348453374624:=DriftSums.close na0o Kq
def b111:Book:=⟨Grid.plan111,naa8,2025,1930319433,6001,11000,1165,883,0,930,4968269863208238076348453374624,13854749722921008,5573702343215479254191250⟩
theorem c111:b111.Checked:=⟨naa9,Grid.audit111.audit,drift111,tail37000,by decide+kernel⟩
theorem drift112:drift 37000 12145 1930319433 185796 6 6001 5 6167=4788812829533833642623461175972:=DriftSums.close na0o Kq
def b112:Book:=⟨Grid.plan112,naa8,2025,1930319433,6001,11000,1165,883,0,930,4788812829533833642623461175972,13854749722921008,5402226948981536164160544⟩
theorem c112:b112.Checked:=⟨naa9,Grid.audit112.audit,drift112,tail37000,by decide+kernel⟩
theorem drift113:drift 37000 12145 1930319433 182224 6 6001 7 6167=4609409587555807493246897691204:=DriftSums.close na0o Kq
def b113:Book:=⟨Grid.plan113,naa8,2025,1930319433,6001,11000,1165,883,0,930,4609409587555807493246897691204,13854749722921008,5473249867863199266862248⟩
theorem c113:b113.Checked:=⟨naa9,Grid.audit113.audit,drift113,tail37000,by decide+kernel⟩
theorem drift114:drift 37000 12145 1930319433 180437 6 6001 9 6167=4478015434595400124842961347906:=DriftSums.close na0o Kq
def b114:Book:=⟨Grid.plan114,naa8,2025,1930319433,6001,11000,1165,883,0,930,4478015434595400124842961347906,13854749722921008,5402781497146840858193884⟩
theorem c114:b114.Checked:=⟨naa9,Grid.audit114.audit,drift114,tail37000,by decide+kernel⟩
theorem drift115:drift 37000 12145 1930319433 178650 6 6001 11 6167=4346621281634992756439025004608:=DriftSums.close na0o Kq
def b115:Book:=⟨Grid.plan115,naa8,2025,1930319433,6001,11000,1165,883,0,930,4346621281634992756439025004608,13854749722921008,5583576626422380244996612⟩
theorem c115:b115.Checked:=⟨naa9,Grid.audit115.audit,drift115,tail37000,by decide+kernel⟩
theorem drift116:drift 37000 12145 1930319433 157213 6 6001 13 6167=3686723711757941664722974751010:=DriftSums.close na0o Kq
def b116:Book:=⟨Grid.plan116,naa8,2025,1930319433,6001,11000,1165,883,0,930,3686723711757941664722974751010,13854749722921008,4601910179638614663291866⟩
theorem c116:b116.Checked:=⟨naa9,Grid.audit116.audit,drift116,tail37000,by decide+kernel⟩
theorem drift117:drift 37000 12145 1930319433 198240 6 6001 17 6167=4623517130921057040049636034556:=DriftSums.close na0o Kq
def b117:Book:=⟨Grid.plan117,naa8,2025,1930319433,6001,11000,1165,883,0,930,4623517130921057040049636034556,13854749722921008,6845645857958061892694788⟩
theorem c117:b117.Checked:=⟨naa9,Grid.audit117.audit,drift117,tail37000,by decide+kernel⟩
theorem drift118:drift 37000 12145 1930319433 191008 6 6001 21 6167=4262343812324360229965645654124:=DriftSums.close na0o Kq
def b118:Book:=⟨Grid.plan118,naa8,2025,1930319433,6001,11000,1165,883,0,930,4262343812324360229965645654124,13854749722921008,4589443622427668934938912⟩
theorem c118:b118.Checked:=⟨naa9,Grid.audit118.audit,drift118,tail37000,by decide+kernel⟩
theorem nz8l:Row 1165 1256 883 0 930 6001 11000 1 24:=
 (Row.extend 8 (Row.extend 4 (Row.extend 2 (Row.single c110) (Row.single c111)) (Row.extend 6 (Row.single c112) (Row.single c113))) (Row.extend 12 (Row.extend 10 (Row.single c114) (Row.single c115)) (Row.extend 16 (Row.single c116) (Row.extend 20 (Row.single c117) (Row.single c118)))))
theorem schedule:Lane 1165 1256 883 0:=⟨row1,row901,nz8k,nz8l⟩
end Iris71.Geo.Radial.Sextic.Catalog
end
section
set_option linter.all false
set_option Elab.async false
namespace Iris71.Geo.Radial.Quintic.Catalog
theorem schedule:Schedule:=
 ⟨⟨col0_0,col1_0,col2_0,col3_0⟩,
  ⟨col0_1,col1_1,col2_1,col3_1⟩,
  ⟨col0_2,col1_2,col2_2,col3_2⟩,
  ⟨col0_3,col1_3,col2_3,col3_3⟩,
  ⟨col0_4,col1_4,col2_4,col3_4⟩⟩
end Iris71.Geo.Radial.Quintic.Catalog
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Catalog
open scoped Classical
variable{g:Decoders}{s:K}{U₀:Finset K}{h:ℕ}
variable{r:I→K}{B₀ V:Polynomial K}{f:Decoders}{a:ℕ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
/-- One motion index supplies both degree bounds. The sextic estimate is
only needed in the first height interval at the larger motion indices. -/
theorem joint_prices(hl:1165≤h)(hu:h≤5547)
  (ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178295≤(marks r (g z)).card)
  (he:(a+953≤B₀.natDegree∧1075≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h):
  ∃m≤h,Tight5 g s U₀ h m ∧
   (h≤1256→883≤ m→ Sextic.Catalog.Price6 g s U₀ h m) ∧
   ∀C τ:ℕ,2*h+m≤C→ C≤τ→47284+h≤τ+2*m→HasMixedLift g s U₀ h τ C:=by
 obtain⟨m,hm,h5,lift⟩:=schedule.refined hl hu ch agree he
 exact⟨m,hm,h5,fun ht hs=>Sextic.Catalog.schedule.components hl ht hm hs ch agree he lift,lift⟩
/-- Price every light quintic in one chord, with the same motion index and price schedule. -/
theorem quintic_prices(hl:1165≤h)(hu:h≤5547)
  (ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178295≤(marks r (g z)).card)
  (he:(a+953≤B₀.natDegree∧1075≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h):
  ∃m≤h,Price5 g s U₀ h m ∧
   ∀C τ:ℕ,2*h+m≤C→ C≤τ→47284+h≤τ+2*m→HasMixedLift g s U₀ h τ C:=by
 obtain⟨m,hm,h5,_,lift⟩:=joint_prices hl hu ch agree he
 exact⟨m,hm,h5.relax,lift⟩
end Iris71.Geo.Radial.Quintic
end
end
