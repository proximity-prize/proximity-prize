import ProximityPrize.SubmissionLower.LegacyPart103
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Linarith
import ArkLib.Data.Polynomial.ResultantSpecialization

set_option linter.all false
set_option Elab.async false

-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 17000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Trim
open Polynomial Finset Module
open scoped Polynomial Classical
variable {m n W B d E a b c j i h k : ℕ}
variable {F R : Type} [Field F] [CommRing R] [Algebra F R]
theorem bump (S : Submodule F R) (x : F) (t : R) (h : ℕ) (r : R)
    (hu : ∀ i ≤ h, t^i * r ∈ S) : (t+algebraMap F R x)^h * r ∈ S := by
  induction h generalizing r with
  | zero => rw [pow_zero];simpa using hu 0 le_rfl
  | succ h ih =>
    rw [pow_succ,mul_assoc,add_mul,mul_add]
    refine S.add_mem (ih _ ?_) ?_
    · intro i hi
      rw [← mul_assoc,← pow_succ]
      exact hu _ (by omega)
    rw [mul_left_comm,← Algebra.smul_def]
    exact S.smul_mem _ (ih _ (fun i hi => hu _ (by omega)))
namespace UnitJet
variable (J : UnitJet R)
def origin (x y : F) : UnitJet R :=
  ⟨J.t+algebraMap F R x,J.u+algebraMap F R y,J.v,J.w⟩
def hull (F : Type) [Field F] [Algebra F R] (W B m : ℕ) :=
  Submodule.span F (Set.range fun i : Box W B (count W m) => J.raw i.t i.x i.y i.z)
theorem fit (hp : J.Hit m) (x y : F)
    (hb : a+b+c ≤ B) (hw : b+2*c ≤ W) :
    (J.origin x y).raw h a b c ∈ J.hull F W B m := by
  unfold origin raw
  dsimp only
  rw [mul_assoc _ _ (J.v^b),mul_assoc _ _ (J.w^c),mul_assoc _ _ (J.w^c)]
  apply bump
  intro l _
  rw [mul_left_comm]
  apply bump
  intro i hi
  rw [mul_left_comm,← mul_assoc,← mul_assoc]
  refine J.reduce _ hp ?_ (by omega : i+b+c ≤ B) hw
  intro h a b c ha hb hc
  obtain ⟨u,h₁,h₂,h₃,h₄⟩ := Box.pick ha hb hc
  exact Submodule.subset_span ⟨u,by simp only [h₁,h₂,h₃,h₄]⟩
theorem hull_dim : finrank F (J.hull F W B m) ≤ width W B (count W m) := by
  unfold hull
  rw [← card_width]
  refine (finrank_span_le_card _).trans ?_
  rw [Set.toFinset_card]
  exact Fintype.card_range_le _
end UnitJet
end Koala73.Trim
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 17000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Trim
open Polynomial Finset Module
open scoped Polynomial Classical
variable {m n W B d E a b c j i h k : ℕ}
variable {F R : Type} [Field F] [CommRing R] [Algebra F R]
variable {N : ℕ → ℕ → ℕ → ℕ} {ι : Type}
def read (x y : F) (m : ℕ) (i : Box W B N) : Place x y m :=
  ((adjust x y m).origin x y).raw i.t i.x i.y i.z
def asTerm (g : F[X]) (i : Box W B N) : F[X] :=
  Polynomial.X^i.t*g^i.x*(hasseDeriv 1 g)^i.y*(hasseDeriv 2 g)^i.z
theorem read_eq (x y : F) (m : ℕ) (i : Box W B N) (g : At x y) :
    read x y m i g = inc x m (asTerm g.val i) := by
  have hs (z : F) : algebraMap F (Here x m) z = inc x m (C z) := by
    rw [C_eq_algebraMap];exact ((inc x m).commutes z).symm
  simp only [read,UnitJet.origin,UnitJet.raw,adjust,Pi.mul_apply,Pi.pow_apply,Pi.add_apply,
    Pi.algebraMap_apply,hs,map_sub,sub_add_cancel,asTerm,map_mul,map_pow]
theorem depend [Fintype ι] {τ : Type} [Fintype τ] {V : ι → Type}
    [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)] (L : ∀ i, Submodule F (V i))
    [∀ i, Module.Finite F (L i)] (a : τ → ∀ i, V i) (ha : ∀ j i, a j i ∈ L i)
    (hb : ∀ i, finrank F (L i) ≤ n) (he : Fintype.card ι * n < Fintype.card τ) :
    ∃ p : τ → F, (∃ j, p j ≠ 0) ∧ ∀ i, ∑ j, p j • a j i = 0 := by
  letI : ∀ i, Module.Free F (L i) := fun _ => Module.Free.of_divisionRing _ _
  let v : τ → ∀ i, L i := fun j i => ⟨a j i,ha j i⟩
  have hn : ¬ LinearIndependent F v := by
    intro hi
    have hc := hi.fintype_card_le_finrank
    rw [finrank_pi_fintype] at hc
    apply he.not_ge
    refine hc.trans ((sum_le_sum (fun i _ => hb i)).trans ?_)
    rw [sum_const,card_univ,smul_eq_mul]
  obtain ⟨p,hp,hne⟩ := Fintype.not_linearIndependent_iff.mp hn
  refine ⟨p,hne,fun i => ?_⟩
  let θ : (∀ i, L i) →ₗ[F] V i := (L i).subtype.comp (LinearMap.proj i)
  have hh := congrArg θ hp
  simp only [map_sum,map_zero,map_smul] at hh
  exact hh
theorem choose [Fintype ι] (x y : ι → F) (hw : W ≤ B)
    (he : Fintype.card ι * width W B (count W m) < width W B N) :
    ∃ p : Box W B N → F, (∃ i, p i ≠ 0) ∧
      ∀ i : ι, ∀ g : At (x i) (y i), (Polynomial.X-C (x i))^m ∣
        ∑ j : Box W B N, C (p j) * asTerm g.val j := by
  let L := fun i => (adjust (x i) (y i) m).hull F W B m
  let a : Box W B N → ∀ i, Place (x i) (y i) m := fun j i => read (x i) (y i) m j
  letI : ∀ i, Module.Finite F (L i) := fun _ => Module.Finite.span_of_finite F (Set.finite_range _)
  rw [← card_width (N:=N)] at he
  obtain ⟨p,hne,hp⟩ := depend L a
    (fun j i => (adjust (x i) (y i) m).fit (hit _ _ _) _ _ (j.cb hw) j.cw)
    (fun i => (adjust (x i) (y i) m).hull_dim) he
  refine ⟨p,hne,fun i g => ?_⟩
  let θ : Place (x i) (y i) m →ₗ[F] Here (x i) m := LinearMap.proj g
  have hh := congrArg θ (hp i)
  simp only [map_sum,map_zero,map_smul] at hh
  rw [← inc_eq,map_sum]
  refine Eq.trans (sum_congr rfl (fun j _ => ?_)) hh
  rw [map_mul,C_eq_algebraMap,AlgHom.commutes,← Algebra.smul_def]
  exact congrArg (p j • ·) (read_eq (x i) (y i) m j g).symm
end Koala73.Trim
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 17000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Trim
open Polynomial Finset Module
open scoped Polynomial Classical
variable {m n W B d E a b c j i h k : ℕ}
variable {F R : Type} [Field F] [CommRing R] [Algebra F R]
variable {N : ℕ → ℕ → ℕ → ℕ} {ι : Type}
def supply (E d a b c : ℕ) := E+(b+2*c)-d*(a+b+c)
theorem eval_assemble (p : Box W B N → F) (g : F[X]) :
    MvPolynomial.eval (jets g) (assemble p) = ∑ i, C (p i)*asTerm g i := by
  rw [assemble,map_sum]
  exact sum_congr rfl fun i _ => mon_eval g i _
theorem benefit {g : F[X]} (hd : 2 ≤ d) (hg : g.natDegree ≤ d)
    (a b c h E : ℕ) (ht : h < supply E d a b c) :
    h+a*g.natDegree+b*(hasseDeriv 1 g).natDegree+c*(hasseDeriv 2 g).natDegree < E := by
  have h₁ : (hasseDeriv 1 g).natDegree + 1 ≤ d := by
    have := natDegree_hasseDeriv_le g 1
    omega
  have h₂ : (hasseDeriv 2 g).natDegree + 2 ≤ d := by
    have := natDegree_hasseDeriv_le g 2
    omega
  have ha := Nat.mul_le_mul_left a hg
  have hb := Nat.mul_le_mul_left b h₁
  have hc := Nat.mul_le_mul_left c h₂
  rw [Nat.mul_add,mul_one] at hb
  rw [Nat.mul_add] at hc
  unfold supply at ht
  rw [Nat.mul_comm d,Nat.add_mul,Nat.add_mul,Nat.mul_comm 2] at ht
  omega
theorem height (hd : 2 ≤ d) {g : F[X]} (hg : g.natDegree ≤ d) (v : F)
    (i : Box W B (supply E d)) : (C v*asTerm g i).natDegree < E := by
  refine lt_of_le_of_lt natDegree_mul_le ?_
  rw [natDegree_C,zero_add,asTerm]
  refine lt_of_le_of_lt (natDegree_mul_le.trans
    (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le le_rfl)) le_rfl)) ?_
  simp only [natDegree_pow,natDegree_X,mul_one]
  exact benefit hd hg _ _ _ _ E i.time
theorem vanish {x : ι → F} (hx : Function.Injective x) {s : Finset ι}
    {g : F[X]} (hd : g.natDegree < m*n) (hs : n ≤ s.card)
    (hv : ∀ i ∈ s, (Polynomial.X-C (x i))^m ∣ g) : g = 0 := by
  have hc : (∏ i ∈ s, (Polynomial.X-C (x i))^m) ∣ g :=
    prod_dvd_of_coprime (fun _ _ _ _ hij => (pairwise_coprime_X_sub_C hx hij).pow) hv
  by_contra h
  have hh := (natDegree_le_of_dvd hc h).trans_lt hd
  rw [natDegree_prod _ _ (fun i _ => pow_ne_zero _ (X_sub_C_ne_zero _))] at hh
  simp only [natDegree_pow,natDegree_X_sub_C,mul_one,sum_const,smul_eq_mul] at hh
  exact hh.not_ge ((Nat.mul_le_mul_left m hs).trans_eq (Nat.mul_comm _ _))
theorem interpolate [Fintype ι] (x y : ι → F) (hx : Function.Injective x)
    (hd : 2 ≤ d) (hw : W ≤ B) (hm : 0 < m*n)
    (he : Fintype.card ι * width W B (count W m) < width W B (supply (m*n) d)) :
    ∃ p : Box W B (supply (m*n) d) → F, assemble p ≠ 0 ∧
      ∀ g : F[X], g.natDegree ≤ d → ∀ s : Finset ι, n ≤ s.card →
        (∀ i ∈ s, g.eval (x i) = y i) → MvPolynomial.eval (jets g) (assemble p) = 0 := by
  obtain ⟨p,hp,hv⟩ := choose x y hw he
  refine ⟨p,assemble_ne hp,fun g hg s hs hf => ?_⟩
  rw [eval_assemble]
  refine vanish hx ?_ hs (fun i hi => hv i ⟨g,hf i hi⟩)
  refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n:=m*n-1) ?_) (by omega)
  intro i _
  exact Nat.le_sub_one_of_lt (height hd hg _ i)
end Koala73.Trim
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 17000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Trim
open Polynomial Finset Module
open scoped Polynomial Classical
variable {m n W B d E a b c j i h k : ℕ}
variable {F R : Type} [Field F] [CommRing R] [Algebra F R]
theorem basis_cost {N : ℕ → ℕ → ℕ → ℕ} (p : Box W B N → F)
    (hw : W ≤ B) {e : Fin 3 →₀ ℕ} (he : e ∈ (assemble p).support) :
    e 0 ≤ B ∧ e 1 + 2*e 2 ≤ W := by
  unfold assemble at he
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp (MvPolynomial.support_sum he)
  rw [MvPolynomial.mem_support_iff,MvPolynomial.coeff_monomial] at hi
  have h' : expon i = e := by by_contra hn;exact hi (ite_eq_right hn)
  subst e
  refine ⟨?_,i.cw⟩
  change i.x ≤ B
  have := i.cb hw
  omega
theorem equation {ι : Type} [Fintype ι] (x y : ι → F) (hx : Function.Injective x)
    (hd : 2 ≤ d) (hw : W ≤ B) (hm : 0 < m*n)
    (he : Fintype.card ι * width W B (count W m) < width W B (supply (m*n) d)) :
    ∃ p : MvPolynomial (Fin 3) F[X], p ≠ 0 ∧
      (∀ e ∈ p.support, e 0 ≤ B ∧ e 1 + 2*e 2 ≤ W) ∧
      ∀ g : F[X], g.natDegree ≤ d → ∀ s : Finset ι, n ≤ s.card →
        (∀ i ∈ s, g.eval (x i) = y i) → MvPolynomial.eval (jets g) p = 0 := by
  obtain ⟨p,hp,hv⟩ := interpolate x y hx hd hw hm he
  exact ⟨_, hp, fun _ he => basis_cost p hw he, hv⟩
end Koala73.Trim
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 17000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Trim
open Polynomial Finset Module
open scoped Polynomial Classical
variable {m n W B d E a b c j i h k : ℕ}
variable {F R : Type} [Field F] [CommRing R] [Algebra F R]
def row (v s l : ℕ) := 2*l*v - s*(l*(l-1))
theorem roll (l v s r : ℕ) (hr : r ≤ l) (h₁ : ∀ i < r, s*i ≤ v)
    (h₂ : ∀ i, r ≤ i → i < l → v ≤ s*i) :
    2*(∑ i ∈ range l, (v-s*i)) = row v s r := by
  have hp : ∑ i ∈ range l, (v-s*i) = ∑ i ∈ range r, (v-s*i) := by
    rw [← Nat.add_sub_of_le hr,sum_range_add]
    refine add_eq_left.mpr (sum_eq_zero fun i hi => Nat.sub_eq_zero_of_le ?_)
    have := mem_range.mp hi
    exact h₂ _ (by omega) (by omega)
  rw [hp,row]
  have hx : (∑ i ∈ range r, (v-s*i)) + s*(∑ i ∈ range r,i) = r*v := by
    rw [mul_sum,← sum_add_distrib]
    refine Eq.trans (sum_congr rfl fun i hi => Nat.sub_add_cancel (h₁ i (mem_range.mp hi))) ?_
    rw [sum_const,card_range,smul_eq_mul]
  rw [mul_assoc,← hx,mul_add,← sum_range_id_mul_two r]
  rw [mul_left_comm 2 s,mul_comm 2 (∑ i ∈ range r, i),Nat.add_sub_cancel]
def due (m l g : ℕ) : ℕ :=
  let z := min l ((g+1)/2)
  row m 3 (min z ((m+2)/3)) + row (m-g-z) 1 (min (l-z) (m-g-z))
theorem due_eq (m l g : ℕ) :
    2*(∑ i ∈ range l, (m-(i+min (2*i) g))) = due m l g := by
  let z := min l ((g+1)/2)
  have hz : z ≤ l := min_le_left _ _
  have hp : ∑ i ∈ range z, (m-(i+min (2*i) g)) = ∑ i ∈ range z, (m-3*i) := by
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    omega
  have hq : ∑ i ∈ range (l-z), (m-(z+i+min (2*(z+i)) g)) =
      ∑ i ∈ range (l-z), (m-g-z-1*i) := by
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    omega
  conv_lhs => rw [← Nat.add_sub_of_le hz,sum_range_add,hp,hq,mul_add]
  unfold due
  exact congrArg₂ (· + ·) (roll _ _ _ _ (min_le_left _ _) (by intros;omega) (by intros;omega))
    (roll _ _ _ _ (min_le_left _ _) (by intros;omega) (by intros;omega))
theorem credit_eq (E d B b c : ℕ) (h : b+c ≤ B) (hd : d*B ≤ E) :
    2*(∑ i ∈ range (B-b-c+1), supply E d i b c) =
    row (E+(b+2*c)-d*(b+c)) d (B-b-c+1) := by
  have hp (i : ℕ) : supply E d i b c = E+(b+2*c)-d*(b+c)-d*i := by
    unfold supply
    rw [add_assoc i b c,Nat.mul_add d i]
    omega
  simp_rw [hp]
  apply roll _ _ _ _ le_rfl _ (by intros;omega)
  intro i hi
  have hc := (Nat.mul_le_mul_left d (show i+(b+c) ≤ B by omega)).trans hd
  rw [Nat.mul_add d i] at hc
  omega
end Koala73.Trim
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 17000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Trim
open Polynomial Finset Module
open scoped Polynomial Classical
variable {m n W B d E a b c j i h k : ℕ}
variable {F R : Type} [Field F] [CommRing R] [Algebra F R]
def acc (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => acc f n + f n
theorem acc_eq (f : ℕ → ℕ) (n : ℕ) : acc f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [acc]
  | succ n ih => rw [acc,ih,sum_range_succ]
def tally (W : ℕ) (f : ℕ → ℕ → ℕ) :=
  acc (fun c => acc (fun b => f b c) (W-2*c+1)) (W/2+1)
theorem tally_eq {N : ℕ → ℕ → ℕ → ℕ} (f : ℕ → ℕ → ℕ)
    (hf : ∀ b c, b+2*c ≤ W → 2*(∑ i ∈ range (B-b-c+1), N i b c) = f b c) :
    2 * width W B N = tally W f := by
  unfold width tally
  rw [acc_eq,mul_sum]
  refine sum_congr rfl fun c hc => ?_
  rw [acc_eq,mul_sum]
  refine sum_congr rfl fun b hb => hf _ _ ?_
  have := mem_range.mp hc
  have := mem_range.mp hb
  omega
def debit (W B m b c : ℕ) := due m (B-b-c+1) (gap W b c)
def credit (B E d b c : ℕ) := row (E+(b+2*c)-d*(b+c)) d (B-b-c+1)
theorem charged : 2 * width W B (count W m) = tally W (debit W B m) :=
  tally_eq _ fun _ _ _ => due_eq _ _ _
theorem earned (hw : W ≤ B) (hd : d*B ≤ E) :
    2 * width W B (supply E d) = tally W (credit B E d) :=
  tally_eq _ fun b c hc => credit_eq _ _ _ _ _ (by omega) hd
end Koala73.Trim
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Tangent
open Polynomial Finset Module
open scoped Polynomial Classical
theorem shift_closed {L : Type*} [Field L] [IsAlgClosed L]
    {p q : L[X]} {m n : ℕ} (hp : p.natDegree = m) (hq : q.natDegree ≤ n) (c : L) :
    resultant (taylor c p) (taylor c q) m n = resultant p q m n := by
  induction m generalizing p with
  | zero =>
    rw [eq_C_of_natDegree_eq_zero hp,taylor_C]
    simp
  | succ m ih =>
    have hn : p ≠ 0 := by intro h; rw [h,natDegree_zero] at hp; omega
    have hd : p.degree ≠ 0 := by rw [degree_eq_natDegree hn,hp]; exact_mod_cast Nat.succ_ne_zero m
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_root p hd
    obtain ⟨u,rfl⟩ := dvd_iff_isRoot.mpr hx
    have hu : u ≠ 0 := right_ne_zero_of_mul hn
    rw [natDegree_mul (X_sub_C_ne_zero x) hu,natDegree_X_sub_C] at hp
    have heu : u.natDegree = m := by omega
    have hq' : (taylor c q).natDegree ≤ n := (natDegree_taylor _ _).trans_le hq
    have h₁ := resultant_mul_left (X-C x) u q n hq
    have h₂ := resultant_mul_left (X-C (x-c)) (taylor c u) (taylor c q) n hq'
    rw [natDegree_X_sub_C,heu,add_comm 1,resultant_X_sub_C_left _ _ _ hq] at h₁
    rw [natDegree_X_sub_C,natDegree_taylor,heu,add_comm 1,resultant_X_sub_C_left _ _ _ hq',
      taylor_eval,sub_add_cancel,ih heu] at h₂
    rw [taylor_mul,map_sub,taylor_X,taylor_C,show X+C c-C x = X-C (x-c) by rw [map_sub]; ring,h₁,h₂]
theorem shift {R : Type*} [CommRing R] [IsDomain R]
    {p q : R[X]} {m n : ℕ} (hp : p.natDegree = m) (hq : q.natDegree ≤ n) (c : R) :
    resultant (taylor c p) (taylor c q) m n = resultant p q m n := by
  let L := AlgebraicClosure (FractionRing R)
  let φ : R →+* L := (algebraMap (FractionRing R) L).comp (algebraMap R (FractionRing R))
  have hi : Function.Injective φ :=
    (algebraMap (FractionRing R) L).injective.comp (IsFractionRing.injective _ _)
  apply hi
  rw [← resultant_map_map,← resultant_map_map,map_taylor,map_taylor]
  exact shift_closed ((natDegree_map_eq_of_injective hi _).trans hp) (natDegree_map_le.trans hq) _
end Koala73.Tangent
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Tangent
open Polynomial Finset Module
open scoped Polynomial Classical
variable {n u e : ℕ}
local notation "Idx" n:arg => Fin (n + 1 + n)
theorem triangle (hu : u ≤ n) :
    (∑ i : Fin n, (u-i.val))*2 = u*(u+1) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => u-i),←sum_range_add_sum_Ico _ hu]
  rw [show ∑ i ∈ Ico u n, (u-i) = 0 from sum_eq_zero fun j hj =>
    Nat.sub_eq_zero_of_le (mem_Ico.mp hj).1,add_zero]
  have hr := sum_range_reflect (fun j : ℕ => j) (u+1)
  rw [Nat.add_sub_cancel,sum_range_succ,show u-u=0 by omega,add_zero] at hr
  rw [hr,sum_range_id_mul_two,Nat.add_sub_cancel,mul_comm]
end Koala73.Tangent
end
end

section
section ZMerged_R6966ProofPadeRank
set_option maxHeartbeats 1200000
set_option maxSynthPendingDepth 12
namespace Research6966.PadeRank
open Polynomial Finset Module
open scoped Polynomial
noncomputable section
def positions (b j : ℕ) : Finset (ℕ×ℕ) :=
  ((range j) ×ˢ (range b)).filter (fun t=>t.1+t.2<b)
variable {K : Type*} [Field K]
end
end Research6966.PadeRank
end ZMerged_R6966ProofPadeRank
end

section
set_option maxHeartbeats 800000
noncomputable section
namespace Lower6960.ThirdPole
open Polynomial
open scoped Polynomial BigOperators Classical
abbrev Seeds (F : Type*) [CommRing F] := MvPolynomial (Fin 2) F
private def view {F : Type*} [CommRing F] (i : Fin 2) :=
  (MvPolynomial.optionEquivLeft F {j : Fin 2 // j≠i}).toRingHom.comp
    (MvPolynomial.rename (R:=F) (Equiv.optionSubtypeNe i).symm).toRingHom
theorem resultant_axis {F : Type*} [Field F] (f g : (Polynomial (Seeds F))) (m n a b : ℕ)
    (i : Fin 2) (hf : ∀ j, (f.coeff j).degreeOf i≤a) (hg : ∀ j, (g.coeff j).degreeOf i≤b) :
    (f.resultant g m n).degreeOf i≤n*a+m*b := by
  have deg (Q : Seeds F) : ((view i) Q).natDegree=Q.degreeOf i :=
    (MvPolynomial.degreeOf_eq_natDegree i Q).symm
  rw [← deg, ← Polynomial.resultant_map_map]
  apply Polynomial.natDegree_resultant_le_of_coeff_natDegree_le
  · intro j; rw [coeff_map,deg]; exact hf j
  · intro j; rw [coeff_map,deg]; exact hg j
end Lower6960.ThirdPole
end
end
