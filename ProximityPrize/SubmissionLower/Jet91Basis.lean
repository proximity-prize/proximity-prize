import ProximityPrize.SubmissionLower.Jet91Split
import ProximityPrize.SubmissionLower.Jet91Indep
import ProximityPrize.SubmissionLower.PolyCycle91

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
namespace Jet91
open K1_13 (Shape)
open K1_13_6_2_4 (Exponent)
open scoped Pointwise

open MvPolynomial
open K1_13_6 K1_13_6_2
open K1_13_6_2_4_1 (Grade)
variable {F : Type*} [Field F]

def Base (A : Shape) (a : MvPolynomial (Fin 5) F) : Prop :=
  ∀ m ∈ a.support, m 0 + m 1 + m 2 + m 3 ≤ A.b ∧
    m 1 + 2*m 2 + 3*m 3 ≤ A.j ∧ m 3 ≤ A.t ∧ m 4=0

noncomputable def twist (a : MvPolynomial (Fin 5) F) (W : Wide) (m : Exponent) :=
  monomial m 1 * a^(2*(m 4-W.u))

noncomputable def band (A : Shape) (a : MvPolynomial (Fin 5) F) (W : Wide) :=
  twist a W '' {m | Allowed A W m}

theorem one_mem (A : Shape) (a : MvPolynomial (Fin 5) F) (W : Wide) : 1 ∈ band A a W := by
  refine ⟨0,?_,?_⟩
  · simp [Allowed]
  · simp [twist, monomial_zero']

theorem band_finite (A : Shape) (a : MvPolynomial (Fin 5) F) (W : Wide) :
    (band A a W).Finite := by
  have hh : {m | Allowed A W m}.Finite := by
    refine (Finsupp.finite_of_degree_le W.L.b).subset ?_
    intro m hm
    rw [Set.mem_ofPred_eq, Finsupp.degree_eq_sum, Fin.sum_univ_five]
    exact le_trans (Nat.le_add_right _ _) hm.1
  exact hh.image _

instance (A : Shape) (a : MvPolynomial (Fin 5) F) (W : Wide) :
    Finite (band A a W) := (band_finite A a W).to_subtype

theorem twist_mem {A : Shape} {a : MvPolynomial (Fin 5) F} (ha : Base A a)
    (W : Wide) (n : ℕ) (m : Exponent) (hn : 2*(m 4-W.u) ≤ n)
    (hb : m 0+m 1+m 2+m 3+m 4+n*A.b ≤ W.L.b)
    (hj : m 1+2*m 2+3*m 3+4*m 4+n*A.j ≤ W.L.j)
    (ht : m 3+2*m 4+n*A.t ≤ W.L.t) (hh : m 4 ≤ W.H) :
    monomial m 1 * a^n ∈ Submodule.span F (band A a W) := by
  induction n generalizing m with
  | zero =>
    have e : 2*(m 4-W.u) = 0 := by omega
    exact Submodule.subset_span ⟨m,by change Allowed A W m; rw [Allowed,e]; exact ⟨hb,hj,ht,hh⟩,
      by rw [twist,e]⟩
  | succ n ih =>
    by_cases he : 2*(m 4-W.u)=n+1
    · exact Submodule.subset_span ⟨m,by change Allowed A W m; rw [Allowed,he]; exact ⟨hb,hj,ht,hh⟩,
        by rw [twist,he]⟩
    rw [pow_succ',←mul_assoc]
    have eq : monomial m 1 * a = ∑ z ∈ a.support, monomial m 1 * monomial z (a.coeff z) := by
      rw [←Finset.mul_sum,← as_sum a]
    rw [eq,Finset.sum_mul]
    refine Submodule.sum_mem _ ?_
    intro z hz
    obtain ⟨bz,jz,tz,oz⟩ := ha z hz
    rw [Nat.succ_mul n] at hb hj ht
    have hu := ih (m+z) (by simp only [Finsupp.add_apply,oz];omega)
      (by simp only [Finsupp.add_apply,oz];omega)
      (by simp only [Finsupp.add_apply,oz];omega)
      (by simp only [Finsupp.add_apply,oz];omega)
      (by simp only [Finsupp.add_apply,oz];omega)
    simpa only [←smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one, monomial_mul_monomial, one_mul]
      using Submodule.smul_mem _ (a.coeff z) hu

theorem mult_mem {A : Shape} {a : MvPolynomial (Fin 5) F} (ha : Base A a)
    {P Q : Wide} {x y : MvPolynomial (Fin 5) F} (hx : x ∈ band A a P)
    (hy : y ∈ band A a Q) : x*y ∈ Submodule.span F (band A a (Plus P Q)) := by
  obtain ⟨m,hm,rfl⟩ := hx
  obtain ⟨n,hn,rfl⟩ := hy
  change Allowed A P m at hm
  change Allowed A Q n at hn
  rw [twist,twist,mul_mul_mul_comm,monomial_mul_monomial,one_mul,← pow_add]
  apply twist_mem ha
  all_goals simp only [Allowed,Plus,Wide.H,Shape.plus,Finsupp.add_apply,Nat.add_mul] at hm hn ⊢
  all_goals omega

theorem two (P : Wide) : Plus P P = Scale 2 P := by
  simp only [Plus,Scale,Shape.plus,Shape.scale,two_mul]

theorem scale_add (m n : ℕ) (W : Wide) : Scale (m+n) W = Plus (Scale m W) (Scale n W) := by
  simp only [Plus,Scale,Shape.plus,Shape.scale,Nat.add_mul]

theorem scale_plus (m : ℕ) (P Q : Wide) :
    Scale m (Plus P Q) = Plus (Scale m P) (Scale m Q) := by
  simp only [Plus,Scale,Shape.plus,Shape.scale,Nat.mul_add]

theorem mult_eq {A : Shape} {a : MvPolynomial (Fin 5) F} (ha : Base A a)
    {P Q : Wide} (hp : Valid A P) (hq : Valid A Q) :
    Submodule.span F (band A a (Scale 2 P)) * Submodule.span F (band A a (Scale 2 Q)) =
      Submodule.span F (band A a (Scale 2 (Plus P Q))) := by
  rw [Submodule.span_mul_span]
  apply le_antisymm
  · rw [scale_plus]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact mult_mem ha hx hy
  · apply Submodule.span_le.mpr
    rintro _ ⟨m,hm,rfl⟩
    obtain ⟨x,hx,y,hy,hs,hw⟩ := split_lattice hp hq m hm
    apply Submodule.subset_span
    refine ⟨twist a (Scale 2 P) x,⟨x,hx,rfl⟩,twist a (Scale 2 Q) y,⟨y,hy,rfl⟩,?_⟩
    dsimp only
    rw [twist,twist,twist,mul_mul_mul_comm,monomial_mul_monomial,one_mul,←pow_add,hs]
    exact congrArg (fun z => monomial m 1 * a^z) hw.symm

theorem span_count {A : Shape} {a : MvPolynomial (Fin 5) F} (ha : Base A a)
    (hn : a ≠ 0) (W : Wide) :
    Module.finrank F (Submodule.span F (band A a (Scale 2 W))) =
      (latticePoints A W).ncard := by
  classical
  let : Fintype (latticePoints A W) := Fintype.ofFinite _
  let f : latticePoints A W → MvPolynomial (Fin 5) F :=
    fun m => twist a (Scale 2 W) m
  have hind : LinearIndependent F f :=
    (twisted_independent 4 hn (fun m hm => (ha m hm).2.2.2)
      (fun z => 2*(z-2*W.u))).comp _ Subtype.val_injective
  have he : Set.range f = band A a (Scale 2 W) := by
    exact Set.range_domRestrict (twist a (Scale 2 W)) (latticePoints A W)
  rw [←he,finrank_span_eq_card hind,←Nat.card_eq_fintype_card,Nat.card_coe_set_eq]

def nil : Wide := ⟨⟨0,0,0⟩,0,0⟩

theorem band_nil (A : Shape) (a : MvPolynomial (Fin 5) F) : band A a nil = 1 := by
  ext p
  constructor
  · rintro ⟨m,hm,rfl⟩
    change Allowed A nil m at hm
    simp only [Allowed,nil] at hm
    have hz : m = 0 := by
      ext i
      fin_cases i <;> simp <;> omega
    rw [hz,Set.mem_one]
    simp [twist,monomial_zero']
  · rintro h
    rw [Set.mem_one] at h
    rw [h]
    exact one_mem _ _ _

theorem scale_one (W : Wide) : Scale 1 W = W := by
  cases W
  simp [Scale,Shape.scale]

theorem scale_zero (W : Wide) : Scale 0 W = nil := by simp [Scale,Shape.scale,nil]

theorem scale_nil (m : ℕ) : Scale m nil = nil := by simp [Scale,Shape.scale,nil]

theorem pow_eq {A : Shape} {a : MvPolynomial (Fin 5) F} (ha : Base A a)
    {W : Wide} (hw : Valid A W) (n : ℕ) :
    (Submodule.span F (band A a (Scale 2 W))) ^ n =
      Submodule.span F (band A a (Scale 2 (Scale n W))) := by
  induction n with
  | zero =>
    rw [pow_zero,scale_zero,scale_nil,band_nil,Submodule.one_eq_span]
    rfl
  | succ n ih =>
    rw [pow_succ,ih,mult_eq ha (valid_scale hw n) hw,scale_add,scale_one]

theorem single_mem (A : Shape) (a : MvPolynomial (Fin 5) F) (W : Wide)
    (hu : 1 ≤ W.u) (hb : 1 ≤ W.L.b) (hj : 4 ≤ W.L.j) (ht : 2 ≤ W.L.t)
    (i : Fin 5) : MvPolynomial.X i ∈ band A a W := by
  refine ⟨Finsupp.single i 1,?_,?_⟩
  · change Allowed A W _
    have hs : Finsupp.single i (1:ℕ) 4 ≤ W.u := by
      rw [Finsupp.single_apply]
      split <;> omega
    rw [Allowed,Nat.sub_eq_zero_of_le hs]
    fin_cases i <;> simp [Wide.H,Finsupp.single_apply] <;> omega
  · have hs : Finsupp.single i (1:ℕ) 4 ≤ W.u := by
      rw [Finsupp.single_apply]
      split <;> omega
    rw [twist,Nat.sub_eq_zero_of_le hs,Nat.mul_zero,pow_zero,mul_one]
    rfl

noncomputable def raws (A : Shape) (a : GeoJets5) (C : Fin 5 → Wide) :
    PolyCycle91.Family := fun i => band A a (C i)

noncomputable def forms (A : Shape) (a : GeoJets5) (C : Fin 5 → Wide) :
    PolyCycle91.Family := fun i => band A a (Scale 2 (C i))

instance fin_forms (A : Shape) (a : GeoJets5) (C : Fin 5 → Wide) (i : Fin 5) :
    Finite (forms A a C i) := band_finite _ _ _ |>.to_subtype

theorem doubled {A : Shape} {a : GeoJets5} (ha : Base A a) (C : Fin 5 → Wide)
    (hu : 1 ≤ (C 4).u) (hb : 1 ≤ (C 4).L.b) (hj : 4 ≤ (C 4).L.j) (ht : 2 ≤ (C 4).L.t) :
    PolyCycle91.Doubled (raws A a C) (forms A a C) := by
  refine ⟨fun _ => one_mem _ _ _,?_,single_mem A a _ hu hb hj ht,fun _ => one_mem _ _ _,?_⟩
  · intro i x hx y hy
    simpa only [two,forms] using mult_mem ha (P:=C i) (Q:=C i) hx hy
  · apply single_mem A a (Scale 2 (C 4))
    all_goals simp only [Scale, Shape.scale]; omega

end Jet91
