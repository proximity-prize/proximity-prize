import ProximityPrize.SubmissionLower.Iris7112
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
