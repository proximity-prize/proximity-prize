-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart110
set_option linter.all false

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
noncomputable section
namespace Lower6960.ShortOde
open Module Polynomial Finset
variable {F E : Type} [Field F] [Field E] [Algebra F E]
theorem root_count {ι : Type} (s : Finset ι) {v : ι → F}
    (inj : Set.InjOn v s) {P : F[X]} (nz : P ≠ 0)
    (zero : ∀ a ∈ s, P.eval (v a) = 0) : s.card ≤ P.natDegree := by
  classical
  rw [← card_image_of_injOn inj]
  apply card_le_degree_of_subset_roots
  intro x hx
  obtain ⟨a, ha, rfl⟩ := mem_image.mp (show x ∈ s.image v from hx)
  exact (mem_roots nz).mpr (zero a ha)
variable (j : F[X] →ₐ[F] E) (A B C₀ : E[X])
def equation (z : F) (P : F[X]) (c : F) : E :=
  A.eval (algebraMap F E z) * j P.derivative +
  B.eval (algebraMap F E z) * j P + C₀.eval (algebraMap F E z) * algebraMap F E c
def system (d : ℕ) (x u y v z : F) :
    (degreeLT F (d+1) × F) →ₗ[F] E × F × F where
  toFun a := (equation j A B C₀ z a.1 a.2,
    (a.1 : F[X]).eval x - a.2 * u, (a.1 : F[X]).eval y - a.2 * v)
  map_add' := by
    rintro ⟨P,c⟩ ⟨Q,t⟩
    apply Prod.ext
    · simp [equation]; ring
    · apply Prod.ext <;> simp <;> ring
  map_smul' := by
    rintro α ⟨P,c⟩
    apply Prod.ext
    · have h : j (C α) = algebraMap F E α := j.commutes α
      simp [equation, Algebra.smul_def, h]; ring
    · apply Prod.ext <;> simp <;> ring
theorem pair_price {D : ℕ} (hA : A.natDegree ≤ D) (hB : B.natDegree ≤ D)
    (hC : C₀.natDegree ≤ D) (d : ℕ) (x u y v z₀ : F)
    (trivial : ∀ P : F[X], P.natDegree ≤ d → ∀ c : F, equation j A B C₀ z₀ P c = 0 →
      P.eval x = c * u → P.eval y = c * v → P = 0 ∧ c = 0)
    {ι : Type} (T : Finset ι) (label : ι → F) (inj : Set.InjOn label T)
    (sol : ∀ a ∈ T, ∃ P : F[X], P.natDegree ≤ d ∧ equation j A B C₀ (label a) P 1 = 0 ∧
      P.eval x = u ∧ P.eval y = v) : T.card ≤ (d+2)*D := by
  classical
  let : Module.Finite F (degreeLT F (d+1)) := Module.Finite.equiv (degreeLTEquiv F (d+1)).symm
  let L := system j A B C₀ d x u y v
  have h₀ : (L z₀).ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨P,c⟩ h
    change (equation j A B C₀ z₀ P c, (P : F[X]).eval x - c*u, (P : F[X]).eval y - c*v) = (0,0,0) at h
    rw [Prod.mk.injEq,Prod.mk.injEq,sub_eq_zero,sub_eq_zero] at h
    have pd : (P : F[X]).natDegree ≤ d := by
      by_cases p : (P : F[X]) = 0
      · simp [p]
      · exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt p).mpr (mem_degreeLT.mp P.property))
    obtain ⟨a,b⟩ := trivial P pd c h.1 h.2.1 h.2.2
    exact Prod.ext (Subtype.ext a) b
  have poly (f : E × F × F →ₗ[F] F) (a : degreeLT F (d+1) × F) :
      ∃ R : F[X], R.natDegree ≤ D ∧ ∀ z, R.eval z = f (L z a) := by
    let P : F[X] := a.1
    let Q := C (j P.derivative) * A + C (j P) * B + C (algebraMap F E a.2) * C₀
    have bound : Q.natDegree ≤ D := natDegree_add_le_of_degree_le
      (natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans hA)
        ((natDegree_C_mul_le _ _).trans hB)) ((natDegree_C_mul_le _ _).trans hC)
    have val (z : F) : Q.eval (algebraMap F E z) = equation j A B C₀ z P a.2 := by
      simp only [Q,equation,eval_add,eval_mul,eval_C]; ring
    obtain ⟨R,r,e⟩ := polynomial_entry (f ∘ₗ LinearMap.inl F E (F × F)) Q D bound
    refine ⟨R + C (f (0, P.eval x - a.2*u, P.eval y - a.2*v)),
      natDegree_add_le_of_degree_le r (by simp), ?_⟩
    intro z
    rw [eval_add, eval_C, e, val, LinearMap.comp_apply, LinearMap.inl_apply, ← map_add]
    simp only [Prod.mk_add_mk, zero_add, add_zero]
    rfl
  obtain ⟨R,nz,deg,zero⟩ := exceptional_polynomial L D poly z₀ h₀
  have size : finrank F (degreeLT F (d+1) × F) = d+2 := by
    rw [finrank_prod, (degreeLTEquiv F (d+1)).finrank_eq, finrank_self, finrank_pi, Fintype.card_fin]
  rw [size] at deg
  refine (root_count T inj nz ?_).trans deg
  intro a ha
  obtain ⟨P,pd,e,m,n⟩ := sol a ha
  have cut : P ∈ degreeLT F (d+1) :=
    mem_degreeLT.mpr ((natDegree_le_iff_degree_le.mp pd).trans_lt (by exact_mod_cast Nat.lt_succ_self d))
  refine zero (label a) ⟨(⟨P,cut⟩,1),fun h=>one_ne_zero (congrArg Prod.snd h),?_⟩
  change (equation j A B C₀ (label a) P 1, P.eval x - 1*u, P.eval y - 1*v) = (0,0,0)
  simp [e,m,n]
end Lower6960.ShortOde
end
end

section
noncomputable section
namespace Lower6960.ShortOde
open Module Polynomial Finset
variable {F E I Γ : Type} [Field F] [Field E] [Algebra F E]
  (j : F[X] →ₐ[F] E) (A B C₀ : E[X]) (z₀ : F)
  (node word : I → F) (d : ℕ)
def clean (i : I) : Prop :=
  ∀ P : F[X], P.natDegree ≤ d → equation j A B C₀ z₀ P 0 = 0 →
    P.eval (node i) = 0 → P = 0
def first (i : I) (P : F[X]) : Prop :=
  P.natDegree ≤ d ∧ equation j A B C₀ z₀ P 1 = 0 ∧ P.eval (node i) = word i
theorem bad_count (hj : Function.Injective j) (nodes : Function.Injective node)
    {p : ℕ} [CharP F p] (small : d < p) (slope : A.eval (algebraMap F E z₀) ≠ 0)
    (s : Finset I) (hs : ∀ i ∈ s, ¬ clean j A B C₀ z₀ node d i) : s.card ≤ d := by
  classical
  rcases s.eq_empty_or_nonempty with h | ⟨a,ha⟩
  · simp [h]
  have bad (i) (hi : i ∈ s) := hs i hi
  unfold clean at bad
  push Not at bad
  obtain ⟨Q,qd,q,_,qn⟩ := bad a ha
  refine (root_count s nodes.injOn qn ?_).trans qd
  intro i hi
  obtain ⟨P,pd,u,e,pn⟩ := bad i hi
  simp only [equation, map_zero, mul_zero, add_zero] at u q
  exact same_zero pn qn (pd.trans_lt small) (qd.trans_lt small)
    (wronskian j.toRingHom hj slope u q) e
theorem first_unique {i : I} (ok : clean j A B C₀ z₀ node d i) {P Q : F[X]}
    (p : first j A B C₀ z₀ node word d i P)
    (q : first j A B C₀ z₀ node word d i Q) : P = Q := by
  rcases p with ⟨pd,pe,px⟩
  rcases q with ⟨qd,qe,qx⟩
  apply sub_eq_zero.mp
  refine ok (P-Q) ((natDegree_sub_le _ _).trans (max_le pd qd)) ?_ ?_
  · simp only [equation, map_zero, mul_zero, add_zero, map_sub, map_one, mul_one] at pe qe ⊢
    linear_combination pe - qe
  · rw [eval_sub,px,qx,sub_self]
theorem first_pair {i : I} (ok : clean j A B C₀ z₀ node d i)
    {y : I} (miss : ¬∃ Q, first j A B C₀ z₀ node word d i Q ∧ Q.eval (node y) = word y)
    (P : F[X]) (pd : P.natDegree ≤ d) (c : F)
    (eq : equation j A B C₀ z₀ P c = 0)
    (px : P.eval (node i) = c * word i) (py : P.eval (node y) = c * word y) :
    P = 0 ∧ c = 0 := by
  by_cases hz : c = 0
  · subst c
    exact ⟨ok P pd eq (by simpa using px),rfl⟩
  exfalso
  apply miss
  refine ⟨c⁻¹ • P, ⟨(natDegree_smul_le _ _).trans pd,?_,?_⟩,?_⟩
  · have aux : equation j A B C₀ z₀ (c⁻¹ • P) 1 =
        algebraMap F E c⁻¹ * equation j A B C₀ z₀ P c := by
      simp only [equation,map_smul,map_one]
      simp only [Algebra.smul_def,map_inv₀]
      have inv : (algebraMap F E c)⁻¹ * algebraMap F E c = 1 :=
        inv_mul_cancel₀ ((map_ne_zero_iff _ (algebraMap F E).injective).mpr hz)
      linear_combination -C₀.eval (algebraMap F E z₀) * inv
    rw [aux,eq,mul_zero]
  · rw [eval_smul,px, smul_eq_mul, inv_mul_cancel_left₀ hz]
  · rw [eval_smul,py, smul_eq_mul, inv_mul_cancel_left₀ hz]
variable [Fintype I]
private theorem ratio {n a d s N H : ℕ} (sa : s ≤ d) (da : d < a) (an : a ≤ n)
    (bound : N * (a-s) ≤ (n-s) * H) : N ≤ (n-d) * H / (a-d) := by
  have sd := sa.trans da.le
  have sn := sd.trans an
  have dn := da.le.trans an
  have h : (n-s) * (a-d) ≤ (n-d) * (a-s) := by
    have diff : (0 : ℤ) ≤ ((n : ℤ)-a) * ((d : ℤ)-s) :=
      mul_nonneg (by omega) (by omega)
    zify [sd,sn,dn,da.le]
    nlinarith only [diff]
  apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt da)).mpr
  apply Nat.le_of_mul_le_mul_right _ (Nat.sub_pos_of_lt (sa.trans_lt da))
  calc
    N * (a-d) * (a-s) = N * (a-s) * (a-d) := by ring
    _ ≤ (n-s) * H * (a-d) := Nat.mul_le_mul_right _ bound
    _ = (n-s) * (a-d) * H := by ring
    _ ≤ (n-d) * (a-s) * H := Nat.mul_le_mul_right _ h
    _ = (n-d) * H * (a-s) := by ring
private theorem first_count {i : I} (ok : clean j A B C₀ z₀ node d i)
    (nodes : Function.Injective node) {a D : ℕ} (da : d < a) (an : a ≤ Fintype.card I)
    (hA : A.natDegree ≤ D) (hB : B.natDegree ≤ D) (hC : C₀.natDegree ≤ D)
    (T : Finset Γ) (label : Γ → F) (linj : Set.InjOn label T)
    (P : Γ → F[X]) (pinj : Set.InjOn P T) (s : Γ → Finset I)
    (size : ∀ γ ∈ T, a ≤ (s γ).card) (val : ∀ γ ∈ T, ∀ k ∈ s γ, (P γ).eval (node k) = word k)
    (deg : ∀ γ ∈ T, (P γ).natDegree ≤ d)
    (ode : ∀ γ ∈ T, equation j A B C₀ (label γ) (P γ) 1 = 0)
    (hit : ∀ γ ∈ T, i ∈ s γ) :
    T.card ≤ (Fintype.card I - d) * ((d+2)*D) / (a-d) + 1 := by
  classical
  let except (γ : Γ) := equation j A B C₀ z₀ (P γ) 1 = 0
  have first_of (γ : Γ) (h : γ ∈ T) (e : except γ) : first j A B C₀ z₀ node word d i (P γ) :=
    ⟨deg γ h, e, val γ h i (hit γ h)⟩
  have few : (T.filter except).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨tx,ex⟩ := mem_filter.mp hx
    obtain ⟨ty,ey⟩ := mem_filter.mp hy
    exact pinj tx ty (first_unique j A B C₀ z₀ node word d ok (first_of x tx ex) (first_of y ty ey))
  let U := T.filter fun γ => ¬ except γ
  have sub : U ⊆ T := filter_subset _ _
  let Y := univ.filter fun y : I =>
    ∃ Q, first j A B C₀ z₀ node word d i Q ∧ Q.eval (node y) = word y
  have overlap (γ : Γ) (h : γ ∈ U) : (s γ ∩ Y).card ≤ d := by
    rcases (s γ ∩ Y).eq_empty_or_nonempty with e | ⟨k,hk⟩
    · simp [e]
    have tg := sub h
    obtain ⟨Q,q,_⟩ := (mem_filter.mp (mem_inter.mp hk).2).2
    have nz : P γ - Q ≠ 0 := by
      intro zero
      apply (mem_filter.mp h).2
      unfold except
      rw [sub_eq_zero.mp zero]
      exact q.2.1
    refine (root_count _ nodes.injOn nz ?_).trans
      ((natDegree_sub_le _ _).trans (max_le (deg γ tg) q.1))
    intro y hy
    obtain ⟨mem,my⟩ := mem_inter.mp hy
    obtain ⟨R,r,ev⟩ := (mem_filter.mp my).2
    rw [eval_sub,val γ tg y mem,first_unique j A B C₀ z₀ node word d ok q r,ev,sub_self]
  let V := (univ : Finset I) \ Y
  let edge (γ : Γ) (y : I) : Prop := y ∈ s γ
  have lower (γ) (h : γ ∈ U) : a-min d Y.card ≤ (bipartiteAbove edge V γ).card := by
    have le : (s γ \ Y).card ≤ (bipartiteAbove edge V γ).card := by
      apply card_le_card
      intro y hy
      have yh := mem_sdiff.mp hy
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, yh.2⟩,yh.1⟩
    have eq := card_sdiff_add_card_inter (s γ) Y
    have h0 := card_le_card (inter_subset_right (s₁:=s γ) (s₂:=Y))
    have h1 := overlap γ h
    have h2 := size γ (sub h)
    omega
  have upper (y) (h : y ∈ V) : (bipartiteBelow edge U y).card ≤ (d+2)*D := by
    have ms : ¬ ∃ Q, first j A B C₀ z₀ node word d i Q ∧ Q.eval (node y) = word y :=
      fun e => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨mem_univ _,e⟩)
    have sub' : bipartiteBelow edge U y ⊆ T := (filter_subset _ _).trans sub
    refine pair_price j A B C₀ hA hB hC d (node i) (word i) (node y) (word y) z₀
      (first_pair j A B C₀ z₀ node word d ok ms) _ label (linj.mono sub') ?_
    intro γ he
    have tg := sub' he
    exact ⟨P γ, deg γ tg, ode γ tg, val γ tg i (hit γ tg),val γ tg y (mem_filter.mp he).2⟩
  have upperV : V.card ≤ Fintype.card I - min d Y.card := by
    rw [show V = univ \ Y from rfl,card_sdiff_of_subset (subset_univ _),card_univ]
    exact Nat.sub_le_sub_left (min_le_right _ _) _
  have bound : U.card ≤ (Fintype.card I - d) * ((d+2)*D) / (a-d) :=
    ratio (min_le_left _ _) da an ((card_mul_le_card_mul edge lower upper).trans
      (Nat.mul_le_mul_right _ upperV))
  have count : (T.filter except).card + U.card = T.card := card_filter_add_card_filter_not except
  omega
def countCap (n a d D : ℕ) := (n-d) * ((n-d) * ((d+2)*D) / (a-d) + 1) / (a-d)
theorem count (hj : Function.Injective j) (nodes : Function.Injective node)
    {p : ℕ} [CharP F p] (small : d < p) (slope : A.eval (algebraMap F E z₀) ≠ 0)
    {a D : ℕ} (da : d < a) (an : a ≤ Fintype.card I)
    (hA : A.natDegree ≤ D) (hB : B.natDegree ≤ D) (hC : C₀.natDegree ≤ D)
    (T : Finset Γ) (label : Γ → F) (linj : Set.InjOn label T)
    (P : Γ → F[X]) (pinj : Set.InjOn P T) (s : Γ → Finset I)
    (size : ∀ γ ∈ T, a ≤ (s γ).card) (val : ∀ γ ∈ T, ∀ k ∈ s γ, (P γ).eval (node k) = word k)
    (deg : ∀ γ ∈ T, (P γ).natDegree ≤ d)
    (ode : ∀ γ ∈ T, equation j A B C₀ (label γ) (P γ) 1 = 0) :
    T.card ≤ countCap (Fintype.card I) a d D := by
  classical
  let X := univ.filter (clean j A B C₀ z₀ node d)
  let Y := univ.filter fun i => ¬ clean j A B C₀ z₀ node d i
  have bad : Y.card ≤ d := bad_count j A B C₀ z₀ node d hj nodes small slope Y
    fun _ h => (mem_filter.mp h).2
  let edge (γ : Γ) (i : I) : Prop := i ∈ s γ
  have lower (γ) (tg : γ ∈ T) : a - Y.card ≤ (bipartiteAbove edge X γ).card := by
    have le : (s γ \ Y).card ≤ (bipartiteAbove edge X γ).card := by
      apply card_le_card
      intro i hi
      have h := mem_sdiff.mp hi
      have ci : clean j A B C₀ z₀ node d i := by
        by_contra e
        exact h.2 (mem_filter.mpr ⟨mem_univ _,e⟩)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ci⟩,h.1⟩
    have eq := card_sdiff_add_card_inter (s γ) Y
    have b := card_le_card (inter_subset_right (s₁ := s γ) (s₂ := Y))
    have c := size γ tg
    omega
  have upper (i) (hi : i ∈ X) :
      (bipartiteBelow edge T i).card ≤ (Fintype.card I - d) * ((d+2)*D) / (a-d) + 1 := by
    have sub : bipartiteBelow edge T i ⊆ T := filter_subset _ _
    exact first_count j A B C₀ z₀ node word d (mem_filter.mp hi).2 nodes da an hA hB hC
      _ label (linj.mono sub) P (pinj.mono sub) s (fun _ h=>size _ (sub h))
      (fun _ h=>val _ (sub h)) (fun _ h=>deg _ (sub h)) (fun _ h=>ode _ (sub h))
      (fun _ h=>(mem_filter.mp h).2)
  have total : X.card + Y.card = Fintype.card I :=
    (card_filter_add_card_filter_not (clean j A B C₀ z₀ node d)).trans card_univ
  have bound := card_mul_le_card_mul edge lower upper
  rw [show X.card = Fintype.card I - Y.card by omega] at bound
  exact ratio bad da an bound
end Lower6960.ShortOde
end
end
