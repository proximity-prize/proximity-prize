import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic
import ProximityPrize.SubmissionLower.FeesDef
import ProximityPrize.SubmissionLower.FeesTotals

section Pack
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
namespace PoleBlock2421
noncomputable section
open MvPolynomial
open scoped BigOperators

abbrev Plane (K : Type) [Field K] := MvPolynomial (Fin 2) K
def powExp (i j : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 i + Finsupp.single 1 j

def readLow (K : Type) [Field K] (d : ℕ) (P : Plane K) : ℕ × ℕ → K :=
  fun ij => if ij.1 + 2*ij.2 < d then P.coeff (powExp ij.1 ij.2) else 0

def vectors (K : Type) [Field K] (x h L d : ℕ) : Set (ℕ × ℕ → K) :=
  {f | ∃ b c : ℕ, L ≤ b+c ∧ b+c ≤ h ∧ b+2*c ≤ 2*x ∧
      f = readLow K d ((1 + X 0)^b * (X 0 + X 1)^c)}

def charge (x h L d : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc L (min h (2*x)),
    ∑ a ∈ Finset.range (min k (2*x-k) + 1),
      if min (k+a) (2*(k-L)+(min k (2*x-k)-a)) < d then 1 else 0


open scoped Pointwise
open Finset
variable {K : Type} [Field K]

private abbrev Exp := Fin 2 →₀ ℕ

/-- Input ordinary degree interval and upper weighted degree. -/
private def Box (l h j : ℕ) (p : Plane K) : Prop :=
  ∀ t ∈ p.support, l ≤ t 0 + t 1 ∧ t 0 + t 1 ≤ h ∧ t 0 + 2*t 1 ≤ j

private def Van (d : ℕ) (p : Plane K) : Prop :=
  ∀ t ∈ p.support, d ≤ t 0 + 2*t 1

private theorem Box.mul {f g : Plane K} {l l' h h' j j' : ℕ}
    (a : Box l h j f) (b : Box l' h' j' g) :
    Box (l+l') (h+h') (j+j') (f*g) := by
  intro t ht
  obtain ⟨i, hi, m, hm, rfl⟩ := Finset.mem_add.mp (support_mul _ _ ht)
  have := a i hi
  have := b m hm
  simp only [Finsupp.add_apply]
  omega

private theorem Box.pow {f : Plane K} {l h j : ℕ} (a : Box l h j f) (n : ℕ) :
    Box (n*l) (n*h) (n*j) (f^n) := by
  induction n with
  | zero =>
    intro i hi
    simp only [pow_zero, support_one, mem_singleton] at hi
    simp [hi]
  | succ n ih =>
    simpa only [pow_succ, Nat.succ_mul] using ih.mul a

private theorem Van.mul {f g : Plane K} {s t : ℕ} (a : Van s f) (b : Van t g) :
    Van (s+t) (f*g) := by
  intro y hy
  obtain ⟨i, hi, m, hm, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hy)
  have := a i hi
  have := b m hm
  simp only [Finsupp.add_apply]
  omega

private theorem Van.pow {f : Plane K} {d : ℕ} (a : Van d f) (n : ℕ) :
    Van (n*d) (f^n) := by
  induction n with
  | zero => intro _ _; simp
  | succ n ih =>
    simpa only [pow_succ, Nat.succ_mul] using ih.mul a

private theorem atoms (P : Exp → Prop) {a b : Plane K}
    (ha : ∀ i ∈ a.support, P i) (hb : ∀ i ∈ b.support, P i) :
    (∀ i ∈ (a+b).support, P i) ∧ (∀ i ∈ (a-b).support, P i) := by
  have h : ∀ i ∈ a.support ∪ b.support, P i :=
    fun i hi => (Finset.mem_union.mp hi).elim (ha i) (hb i)
  exact ⟨fun i hi => h i (support_add hi),fun i hi => h i (support_sub _ _ _ hi)⟩

private theorem atomAdd {P : Exp → Prop} {a b : Plane K}
    (ha : ∀ i ∈ a.support, P i) (hb : ∀ i ∈ b.support, P i) :
    ∀ i ∈ (a+b).support, P i := (atoms P ha hb).1

private theorem atomSub {P : Exp → Prop} {a b : Plane K}
    (ha : ∀ i ∈ a.support, P i) (hb : ∀ i ∈ b.support, P i) :
    ∀ i ∈ (a-b).support, P i := (atoms P ha hb).2

private theorem baseA : Box 0 1 2 (1 - X 0 + X 1 : Plane K) := by
  unfold Box
  apply atomAdd
  · apply atomSub <;> simp only [support_X,support_one,mem_singleton] <;> simp
  · simp only [support_X,mem_singleton]; simp

private theorem baseB : Box 1 1 2 (X 0 - X 1 : Plane K) := by
  unfold Box
  apply atomSub <;> simp only [support_X,mem_singleton] <;> simp

private theorem baseC : Box 1 1 2 (X 1 : Plane K) := by
  simp only [Box,support_X,mem_singleton]; simp

private theorem baseD : Box 1 2 2 ((X 0)^2 - X 0 - X 1 : Plane K) := by
  unfold Box
  apply atomSub
  · apply atomSub
    · have h : Box 1 1 1 (X 0 : Plane K) := by simp only [Box,support_X,mem_singleton]; simp
      intro t ht
      have := h.pow 2 t ht
      omega
    · simp only [support_X,mem_singleton]; simp
  · simp only [support_X,mem_singleton]; simp

private theorem baseE : Box 0 1 1 (X 0 - 1 : Plane K) := by
  unfold Box
  apply atomSub <;> simp only [support_X,support_one,mem_singleton] <;> simp

private theorem baseF : Box 1 1 1 (X 0 : Plane K) := by
  simp only [Box,support_X,mem_singleton]; simp

private def row (K : Type) [Field K] (a b e r z : ℕ) : Plane K :=
  (1 - X 0 + X 1)^r * (X 0 - X 1)^(a-r) * (X 1)^b *
    ((X 0)^2 - X 0 - X 1)^(z/2) * (X 0 - 1)^(z%2) * (X 0)^(e-z)

private def solution (K : Type) [Field K] (x L k a : ℕ) : Plane K :=
  let v := min k (2*x-k)
  let e := k-v
  let r := min a (k-L)
  let z := min e (2*(k-L-r))
  row K a (v-a) e r z

private theorem fits {x h L k a : ℕ}
    (hl : L ≤ k) (hh : k ≤ h) (hj : k ≤ 2*x) (ha : a ≤ min k (2*x-k)) :
    Box L h (2*x) (solution K x L k a) := by
  let v := min k (2*x-k)
  let e := k-v
  let r := min a (k-L)
  let z := min e (2*(k-L-r))
  intro t ht
  have a0 := (baseA (K := K)).pow r
  have a1 := a0.mul (baseB.pow (a-r))
  have a2 := a1.mul (baseC.pow (v-a))
  have a3 := a2.mul (baseD.pow (z/2))
  have a4 := a3.mul (baseE.pow (z%2))
  have h := a4.mul (baseF.pow (e-z)) t ht
  simp only [Nat.mul_zero, Nat.mul_one] at h
  omega

private def substTwo (K : Type) [Field K] : Plane K →ₐ[K] Plane K :=
  aeval ![1 + X 0, X 0 + X 1]

private theorem phi0 : substTwo K (X 0) = 1 + X 0 := by
  simp [substTwo]
private theorem phi1 : substTwo K (X 1) = X 0 + X 1 := by
  simp [substTwo]

private theorem vanRow (a b e r z : ℕ) :
    Van (2*r+b+z) (substTwo K (row K a b e r z)) := by
  have hw : Van 1 (X 0 : Plane K) := by simp only [Van,support_X,mem_singleton]; simp
  have hu : Van 2 (X 1 : Plane K) := by simp only [Van,support_X,mem_singleton]; simp
  have h1 : Van 2 (substTwo K (1-X 0+X 1)) := by
    rw [show substTwo K (1-X 0+X 1) = X 1 by simp only [map_add,map_sub,map_one,phi0,phi1]; ring]
    exact hu
  have h2 : Van 0 (substTwo K (X 0-X 1)) := by intro _ _; omega
  have h3 : Van 1 (substTwo K (X 1)) := by
    rw [phi1]
    unfold Van
    apply atomAdd <;> simp only [support_X,mem_singleton] <;> simp
  have h4 : Van 2 (substTwo K (X 0^2-X 0-X 1)) := by
    rw [show substTwo K (X 0^2-X 0-X 1) = X 0^2-X 1 by
      simp only [map_sub,map_pow,phi0,phi1]; ring]
    exact atomSub (hw.pow 2) hu
  have h5 : Van 1 (substTwo K (X 0-1)) := by
    simpa only [map_sub,phi0,map_one,add_sub_cancel_left] using hw
  have h6 : Van 0 (substTwo K (X 0)) := by intro _ _; omega
  intro t ht
  simp only [row,map_mul,map_pow] at ht
  have h := (((((h1.pow r).mul (h2.pow (a-r))).mul
    (h3.pow b)).mul (h4.pow (z/2))).mul (h5.pow (z%2))).mul (h6.pow (e-z)) t ht
  simp only [Nat.mul_zero, Nat.mul_one] at h
  omega

private def saving (x L k a : ℕ) := min (k+a) (2*(k-L)+(min k (2*x-k)-a))

private theorem vanSolution {x L k a : ℕ}
    (hl : L ≤ k) (ha : a ≤ min k (2*x-k)) :
    Van (saving x L k a) (substTwo K (solution K x L k a)) := by
  let v := min k (2*x-k)
  let e := k-v
  let r := min a (k-L)
  let z := min e (2*(k-L-r))
  have : saving x L k a = 2*r + (v-a) + z := by unfold saving; omega
  rw [this]
  exact vanRow _ _ _ _ _

/-- We use lexicographic order on the input, where V dominates W. -/
private abbrev ord : MonomialOrder (Fin 2) := MonomialOrder.lex
private abbrev V : Exp := Finsupp.single 0 1
private abbrev W : Exp := Finsupp.single 1 1

private def Top (f : Plane K) (i : Exp) : Prop := f ≠ 0 ∧ ord.degree f = i

private theorem Top.mul {f g : Plane K} {i j : Exp} (hf : Top f i) (hg : Top g j) :
    Top (f*g) (i+j) :=
  ⟨mul_ne_zero hf.1 hg.1, by rw [ord.degree_mul hf.1 hg.1, hf.2, hg.2]⟩

private theorem Top.pow {f : Plane K} {i : Exp} (hf : Top f i) (n : ℕ) :
    Top (f^n) (n • i) :=
  ⟨pow_ne_zero _ hf.1, by rw [ord.degree_pow, hf.2]⟩

private theorem makeTop {f : Plane K} {i : Exp} (h : ord.degree f = i) (hne : i ≠ 0) :
    Top f i := ⟨ord.ne_zero_of_degree_ne_zero (by rw [h]; exact hne),h⟩

private theorem topRow (a b e r z : ℕ) (hr : r ≤ a) (hz : z ≤ e) :
    Top (row K a b e r z) (powExp (e+a) b) := by
  have v0 : V ≠ 0 := by simp [V]
  have w0 : W ≠ 0 := by simp [W]
  have wv : ord.toSyn W < ord.toSyn V :=
    MonomialOrder.lex_lt_iff.mpr (Finsupp.Lex.single_lt_iff.mpr (by decide))
  have vpos : 0 < ord.toSyn V :=
    ord.toSyn_lt_iff_ne_zero.mpr ((ord.toSyn_eq_zero_iff V).not.mpr v0)
  have v2 : ord.toSyn V < ord.toSyn (2 • V) := by
    rw [two_smul,map_add]; exact lt_add_of_pos_right _ vpos
  have he : ord.degree (X 0 - 1 : Plane K) = V := by
    apply (ord.degree_sub_of_lt ?_).trans ord.degree_X
    rw [ord.degree_X, ord.degree_one, map_zero]
    exact vpos
  have ha : Top (1-X 0+X 1 : Plane K) V := by
    apply makeTop _ v0
    rw [← neg_sub (X 0 : Plane K) 1, ord.degree_add_of_lt, ord.degree_neg, he]
    rw [ord.degree_X, ord.degree_neg, he]
    exact wv
  have hb : Top (X 0-X 1 : Plane K) V := by
    apply makeTop _ v0
    rw [ord.degree_sub_of_lt,ord.degree_X]
    rw [ord.degree_X,ord.degree_X]
    exact wv
  have hc : Top (X 1 : Plane K) W := makeTop ord.degree_X w0
  have hd : Top (X 0^2-X 0-X 1 : Plane K) (2 • V) := by
    have hd1 : ord.degree (X 0^2-X 0 : Plane K) = 2 • V := by
      rw [ord.degree_sub_of_lt,ord.degree_pow,ord.degree_X]
      rw [ord.degree_pow,ord.degree_X]
      exact v2
    apply makeTop _ (by simp [V,two_smul])
    rw [ord.degree_sub_of_lt,hd1]
    rw [ord.degree_X,hd1]
    exact wv.trans v2
  have hf : Top (X 0 : Plane K) V := makeTop ord.degree_X v0
  have ht := (((((ha.pow r).mul (hb.pow (a-r))).mul (hc.pow b)).mul
    (hd.pow (z/2))).mul ((makeTop he v0).pow (z%2))).mul (hf.pow (e-z))
  unfold row
  convert ht using 1
  ext m
  fin_cases m <;> simp [powExp,V,W]
  omega

private abbrev Idx (x h L : ℕ) :=
  Σ k : ↥(Icc L (min h (2*x))), Fin (min k.val (2*x-k.val)+1)

private def basisRow (K : Type) [Field K] {x h L : ℕ} (i : Idx x h L) : Plane K :=
  solution K x L i.1.val i.2.val

private theorem basisTop {x h L : ℕ} (i : Idx x h L) :
    Top (basisRow K i) (powExp ((i.1.val - min i.1.val (2*x-i.1.val)) + i.2.val)
      (min i.1.val (2*x-i.1.val)-i.2.val)) := by
  exact topRow _ _ _ _ _ (min_le_left _ _) (min_le_left _ _)

private theorem keyInj {x h L : ℕ} :
    Function.Injective (fun i : Idx x h L => ord.toSyn (ord.degree (basisRow K i))) := by
  rintro ⟨k,a⟩ ⟨k',a'⟩ heq
  have h1 := ord.toSyn.injective heq
  rw [(basisTop _).2,(basisTop _).2] at h1
  have hv := congrArg (fun e : Exp => e 0) h1
  have hw := congrArg (fun e : Exp => e 1) h1
  simp [powExp] at hv hw
  have av := a.isLt
  have av' := a'.isLt
  have e : k = k' := by apply Subtype.ext; omega
  subst k'
  have e' : a = a' := by apply Fin.ext; omega
  subst a'
  rfl

private theorem basisLI (x h L : ℕ) :
    LinearIndependent K (fun i : Idx x h L => basisRow K i) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  by_contra hi
  let u := univ.filter (fun j : Idx x h L => g j ≠ 0)
  let key := fun j : Idx x h L => ord.toSyn (ord.degree (basisRow K j))
  obtain ⟨m, hm, hmax⟩ := u.exists_max_image key ⟨i, mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let t := ord.degree (basisRow K m)
  have hn : g m ≠ 0 := (mem_filter.mp hm).2
  have ht : (basisRow K m).coeff t ≠ 0 :=
    mem_support_iff.mp (ord.degree_mem_support (basisTop m).1)
  have hc := congrArg (fun p : Plane K => p.coeff t) hg
  simp only [coeff_sum,coeff_smul,AddMonoidAlgebra.coeff_zero,smul_eq_mul] at hc
  rw [Finset.sum_eq_single m] at hc
  · exact mul_ne_zero hn ht hc
  · intro j hj hjm
    by_cases hj0 : g j = 0
    · rw [hj0,zero_mul]
    have hlt : key j < key m :=
      lt_of_le_of_ne (hmax j (mem_filter.mpr ⟨hj,hj0⟩)) (fun e => hjm (keyInj e))
    rw [ord.coeff_eq_zero_of_lt hlt,mul_zero]
  · simp

private def input (K : Type) [Field K] {x h L : ℕ} (i : Idx x h L) : Plane K :=
  X 0 ^ (i.1.val - i.2.val) * X 1 ^ i.2.val

private theorem monomial_mem {x h L b c : ℕ}
    (hl : L ≤ b+c) (hh : b+c ≤ h) (hj : b+2*c ≤ 2*x) :
    (X 0 ^ b * X 1 ^ c : Plane K) ∈ Set.range (input K (x:=x) (h:=h) (L:=L)) := by
  let k : ↥(Icc L (min h (2*x))) := ⟨b+c, mem_Icc.mpr ⟨hl, by omega⟩⟩
  have hc : c < min k.val (2*x-k.val)+1 := by dsimp [k]; omega
  refine ⟨⟨k,⟨c,hc⟩⟩,?_⟩
  simp [input,k]

private theorem powExp_inv (m : Exp) : powExp (m 0) (m 1) = m := by
  ext i
  fin_cases i <;> simp [powExp]

private theorem basis_mem {x h L : ℕ} (i : Idx x h L) :
    basisRow K i ∈ Submodule.span K (Set.range (input K (x:=x) (h:=h) (L:=L))) := by
  have hk := mem_Icc.mp i.1.property
  have ha := i.2.isLt
  have hbox : Box L h (2*x) (basisRow K i) :=
    fits hk.1 (le_min_iff.mp hk.2).1 (le_min_iff.mp hk.2).2 (Nat.le_of_lt_succ ha)
  rw [MvPolynomial.as_sum (basisRow K i)]
  apply Submodule.sum_mem
  intro m hm
  obtain ⟨hl,hh,hj⟩ := hbox m hm
  have hv := Submodule.subset_span (R := K) (monomial_mem (K:=K) hl hh hj)
  have he := Submodule.smul_mem _ ((basisRow K i).coeff m) hv
  have hpow : Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) = m := powExp_inv m
  simpa only [X_pow_eq_monomial,monomial_mul_monomial,hpow,smul_monomial,
    one_mul,smul_eq_mul,mul_one] using he

private theorem spanning (x h L : ℕ) :
    Submodule.span K (Set.range (basisRow K (x:=x) (h:=h) (L:=L))) =
      Submodule.span K (Set.range (input K (x:=x) (h:=h) (L:=L))) := by
  have : Module.Finite K ↥(Submodule.span K (Set.range (input K (x:=x) (h:=h) (L:=L)))) :=
    Module.Finite.span_of_finite K (Set.finite_range _)
  apply Submodule.eq_of_le_of_finrank_le
  · rw [Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact basis_mem i
  · rw [finrank_span_eq_card (basisLI (K:=K) x h L)]
    exact finrank_range_le_card _

private def blockMap (K : Type) [Field K] (d : ℕ) : Plane K →ₗ[K] (ℕ × ℕ → K) where
  toFun p := readLow K d (substTwo K p)
  map_add' p q := by
    ext t
    simp only [readLow,map_add,AddMonoidAlgebra.coeff_add,Pi.add_apply]
    split <;> simp
  map_smul' a p := by
    ext t
    simp only [readLow,map_smul,coeff_smul,Pi.smul_apply,RingHom.id_apply]
    split <;> simp

private theorem vectors_le (K : Type) [Field K] (x h L d : ℕ) :
    vectors K x h L d ⊆
      blockMap K d '' Set.range (input K (x:=x) (h:=h) (L:=L)) := by
  rintro f ⟨b,c,hl,hh,hj,rfl⟩
  refine ⟨_,monomial_mem hl hh hj,?_⟩
  change readLow K d (substTwo K (X 0 ^ b * X 1 ^ c)) = _
  rw [map_mul,map_pow,map_pow,phi0,phi1]

theorem block_finite (K : Type) [Field K] (x h L d : ℕ) :
    Module.Finite K (Submodule.span K (vectors K x h L d)) :=
  Module.Finite.span_of_finite K
    (((Set.finite_range _).image (blockMap K d)).subset (vectors_le K x h L d))

private def keep {x h L : ℕ} (d : ℕ) (i : Idx x h L) : Prop :=
  saving x L i.1.val i.2.val < d

private instance keepDec {x h L : ℕ} (d : ℕ) (i : Idx x h L) : Decidable (keep d i) := by
  unfold keep
  infer_instance

private theorem discard {x h L d : ℕ} (i : Idx x h L)
    (hd : ¬ keep d i) : blockMap K d (basisRow K i) = 0 := by
  have hk := mem_Icc.mp i.1.property
  have hvan : Van (saving x L i.1.val i.2.val) (substTwo K (basisRow K i)) :=
    vanSolution hk.1 (Nat.le_of_lt_succ i.2.isLt)
  ext t
  change (if t.1 + 2*t.2 < d then
      (substTwo K (basisRow K i)).coeff (powExp t.1 t.2) else 0) = 0
  split
  · rename_i ht
    by_contra hne
    have hw := hvan _ (mem_support_iff.mpr hne)
    simp [powExp] at hw
    unfold keep at hd
    omega
  · rfl

private abbrev Active (x h L d : ℕ) := {i : Idx x h L // keep d i}

private theorem charge_eq (x h L d : ℕ) [Fintype (Active x h L d)] :
    Fintype.card (Active x h L d) = charge x h L d := by
  classical
  unfold Active
  rw [Fintype.card_subtype]
  have count : (univ.filter (keep d : Idx x h L → Prop)).card =
      ∑ i : Idx x h L, if keep d i then 1 else 0 := by
    rw [Finset.sum_boole,Nat.cast_id]
  rw [count,Fintype.sum_sigma]
  unfold charge
  conv_rhs => rw [← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact Fin.sum_univ_eq_sum_range (fun a =>
    if saving x L k.val a < d then 1 else 0) (min k.val (2*x-k.val)+1)

/-- A weighted truncation keeps at most one vector per active index. -/
theorem block_bound (K : Type) [Field K] (x h L d : ℕ) :
    Module.finrank K (Submodule.span K (vectors K x h L d)) ≤ charge x h L d := by
  classical
  let v : Active x h L d → (ℕ × ℕ → K) := fun i => blockMap K d (basisRow K i.val)
  have : Module.Finite K ↥(Submodule.span K (Set.range v)) :=
    Module.Finite.span_of_finite K (Set.finite_range _)
  have hle : Submodule.span K (vectors K x h L d) ≤ Submodule.span K (Set.range v) := by
    refine (Submodule.span_mono (vectors_le K x h L d)).trans ?_
    rw [← Submodule.map_span,← spanning,Submodule.map_span,Submodule.span_le]
    rintro _ ⟨p,⟨i,rfl⟩,rfl⟩
    by_cases hk : keep d i
    · exact Submodule.subset_span (Set.mem_range.mpr ⟨⟨i,hk⟩,rfl⟩)
    · rw [discard i hk]
      exact Submodule.zero_mem _
  exact (Submodule.finrank_mono hle).trans
    ((finrank_range_le_card v).trans_eq (charge_eq x h L d))

#print axioms block_finite
#print axioms block_bound
end
end PoleBlock2421
end Pack

section Pack
/- Rank at one total degree, split into the two groups of nonpositive offsets.
   The projection loss is handled without subtracting ranks. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000
namespace Koala6971.TrimBank.Window2421.Fees
open Finset
open scoped BigOperators

def bot (k n C : ℕ) : ℕ := max k (n-C)
def top (k n : ℕ) : ℕ := min n (min 6789 (10480-2*k))
def width (k n C : ℕ) : ℕ := top k n + 1 - bot k n C
def U (n : ℕ) : ℕ := min n 6789
def L (h n C : ℕ) : ℕ := h + (n-C) - U n
def lowCharge (n C s : ℕ) : ℕ :=
  ∑ k ∈ Finset.range 2259,
    ∑ _c ∈ Finset.range (min k (2258-k) + 1),
      min (width k n C) (6789-s-k)
def posCharge (n C : ℕ) : ℕ :=
  ∑ k ∈ Finset.range 2259,
    ∑ c ∈ Finset.range (min k (2258-k) + 1),
      width k n C * (k+c)

def raw (k n C : ℕ) := U n + 1 - bot k n C
def degs (k n C : ℕ) := Ico k (k + raw k n C)
def retain (k c l : ℕ) := min (k+c) (2*(k-l)+(min k (2258-k)-c))
def due (k c h n C s : ℕ) := if retain k c (L h n C) < 9047-s-h then 1 else 0
def upper (n C s : ℕ) : ℕ :=
  ∑ h ∈ Icc (6789-s) (U n), ∑ k ∈ Icc (L h n C) (min h 2258),
    ∑ c ∈ range (min k (2258-k)+1), due k c h n C s

def invoice (n C s : ℕ) :=
  ∑ k ∈ range 2259, ∑ c ∈ range (min k (2258-k)+1),
    ∑ h ∈ degs k n C, due k c h n C s

def basic (n C : ℕ) :=
  ∑ k ∈ range 2259, ∑ c ∈ range (min k (2258-k)+1), raw k n C * (k+c)

def shortBill (n C s : ℕ) :=
  ∑ k ∈ range 2259, ∑ _c ∈ range (min k (2258-k)+1),
    min (raw k n C) (6789-s-k)

theorem degs_iff {k n C h : ℕ} :
    h ∈ degs k n C ↔ k ≤ h ∧ h ≤ U n ∧ L h n C ≤ k := by
  simp only [degs, mem_Ico, raw, bot, L]
  omega

private theorem high_swap (n C s : ℕ) :
    upper n C s =
      ∑ k ∈ range 2259, ∑ c ∈ range (min k (2258-k)+1),
        ∑ h ∈ degs k n C, if 6789-s ≤ h then due k c h n C s else 0 := by
  have extK (h : ℕ) : Icc (L h n C) (min h 2258) =
      (range 2259).filter (fun k => L h n C ≤ k ∧ k ≤ h) := by
    ext k
    simp only [mem_filter, mem_range, mem_Icc]
    omega
  unfold upper
  simp_rw [extK, sum_filter, ite_sum_zero] 
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [← sum_filter, ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext h
  simp only [mem_filter, mem_Icc, degs_iff]
  omega

private theorem small_count (k n C s : ℕ) :
    min (raw k n C) (6789-s-k) =
    ∑ h ∈ degs k n C, if h < 6789-s then 1 else 0 := by
  have ht : (degs k n C).filter (fun h => h < 6789-s) =
      Ico k (min (k+raw k n C) (6789-s)) := by
    ext h
    simp only [degs, mem_filter, mem_Ico]
    omega
  rw [← sum_filter, ht, sum_const_nat (m := 1) (fun _ _ => rfl), mul_one, Nat.card_Ico]
  omega

theorem full_join (n C s : ℕ) :
    shortBill n C s + upper n C s = invoice n C s := by
  rw [high_swap]
  unfold shortBill invoice
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun c hc => ?_
  rw [small_count, ← sum_add_distrib]
  refine sum_congr rfl fun h _ => ?_
  by_cases hh : h < 6789-s
  · rw [ite_eq_left hh, ite_eq_right (by omega), add_zero, due, ite_eq_left]
    unfold retain
    simp only [mem_range] at hk hc
    omega
  · rw [ite_eq_right hh, ite_eq_left (by omega), zero_add]

end Koala6971.TrimBank.Window2421.Fees
end Pack

section Pack
/- The high columns removed from a seed interval have the same cost as a suffix
   of the consecutive powers before projection. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
namespace Koala6971.TrimBank.Window2421.Fees
open Finset
open scoped BigOperators

def rowBill (k c w : ℕ) :=
  w*(k+c) + ∑ s ∈ range 9047, min w (6789-s-k)
def cutRange (k : ℕ) := Icc (min 6789 (10480-2*k)+1) 6789
def price (k c n C q : ℕ) := k+c+6789-q + (n-(C+k))
def trimOne (k c n C : ℕ) :=
  ∑ q ∈ cutRange k, if n ∈ Icc q (q+C) then price k c n C q else 0
def trimAt (n C : ℕ) : ℕ :=
  ∑ k ∈ range 2259, ∑ c ∈ range (min k (2258-k)+1), trimOne k c n C

private theorem rowSum (k c w : ℕ) :
    rowBill k c w = ∑ i ∈ range w, (k+c+(6789-k-i)) := by
  have eq (s : ℕ) : min w (6789-s-k) =
      ∑ i ∈ range w, if i+s+k < 6789 then 1 else 0 := by
    have hf : (range w).filter (fun i => i+s+k < 6789) = range (min w (6789-s-k)) := by
      ext i
      simp only [mem_range, mem_filter]
      omega
    rw [← sum_filter,hf,sum_const_nat (m := 1) (fun _ _ => rfl),mul_one,card_range]
  unfold rowBill
  simp_rw [eq]
  rw [sum_comm,sum_add_distrib,sum_const_nat (m := k+c) (fun _ _ => rfl),card_range]
  refine congrArg (fun x : ℕ => w*(k+c)+x) ?_
  refine sum_congr rfl fun i _ => ?_
  have hf : (range 9047).filter (fun s => i+s+k < 6789) = range (6789-k-i) := by
    ext s
    simp only [mem_range,mem_filter]
    omega
  rw [← sum_filter,hf,sum_const_nat (m := 1) (fun _ _ => rfl),mul_one,card_range]

private theorem rowQ (k c n C t : ℕ) (ht : t ≤ 6789) :
    rowBill k c (t+1-bot k n C) =
      ∑ q ∈ Ico (bot k n C) (t+1), price k c n C q := by
  rw [rowSum, sum_Ico_eq_sum_range]
  refine sum_congr rfl fun i hi => ?_
  simp only [mem_range] at hi
  unfold price
  unfold bot at *
  omega

private theorem rowJoin (k c n C : ℕ) (hk : k < 2259) :
    rowBill k c (width k n C) + trimOne k c n C = rowBill k c (raw k n C) := by
  have t : (cutRange k).filter (fun q => n ∈ Icc q (q+C)) =
     Ico (max (bot k n C) (top k n + 1)) (U n+1) := by
    ext q
    simp only [mem_filter,cutRange,mem_Icc,mem_Ico,bot,top,U]
    omega
  unfold trimOne raw width
  rw [← sum_filter,t,rowQ _ _ _ _ _ (by unfold top; omega),rowQ _ _ _ _ _ (by unfold U; omega)]
  rw [← sum_union]
  · refine sum_congr ?_ fun _ _ => rfl
    ext q
    simp only [mem_union,mem_Ico,top,U]
    omega
  · rw [disjoint_left]
    intro q h1 h2
    simp only [mem_Ico] at *
    omega

private theorem consolidate (w : ℕ → ℕ) :
    ((∑ k ∈ range 2259, ∑ c ∈ range (min k (2258-k)+1), w k * (k+c)) +
       ∑ s ∈ range 9047, ∑ k ∈ range 2259, ∑ _c ∈ range (min k (2258-k)+1),
         min (w k) (6789-s-k)) =
    ∑ k ∈ range 2259, ∑ c ∈ range (min k (2258-k)+1), rowBill k c (w k) := by
  rw [sum_comm (s := range 9047), ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm (s := range 9047), ← sum_add_distrib]
  rfl

theorem price_at (n C : ℕ) :
    posCharge n C + (∑ s ∈ range 9047, (lowCharge n C s + upper n C s)) + trimAt n C =
    basic n C + ∑ s ∈ range 9047, invoice n C s := by
  simp_rw [← full_join]
  rw [sum_add_distrib, sum_add_distrib, ← add_assoc, add_right_comm, ← add_assoc (basic n C)]
  unfold posCharge lowCharge basic shortBill trimAt
  rw [consolidate (fun k => width k n C), consolidate (fun k => raw k n C), ← sum_add_distrib]
  refine congrArg (fun x : ℕ => x+(∑ s ∈ range 9047, upper n C s)) ?_
  refine sum_congr rfl fun k hk => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun c _ => rowJoin k c n C (mem_range.mp hk)

end Koala6971.TrimBank.Window2421.Fees
end Pack

section Pack
/- Sum first over the nonpositive offsets, then over degrees and seed powers. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000
namespace Koala6971.TrimBank.Window2421.Fees
open Finset
open scoped BigOperators

private theorem number_due (k c h n C : ℕ) :
    (∑ s ∈ range 9047, due k c h n C s) = 9047-h-retain k c (L h n C) := by
  have eq : (range 9047).filter (fun s => retain k c (L h n C) < 9047-s-h) =
      range (9047-h-retain k c (L h n C)) := by
    ext s
    simp only [mem_filter, mem_range]
    omega
  unfold due
  rw [← sum_filter, eq, sum_const_nat (m := 1) (fun _ _ => rfl), mul_one, card_range]

def entry (k c h n C : ℕ) := 9047-h + 2*(c+(n-(6789+C-h))-min k 1129)

private theorem complete_entry {k c h n C : ℕ} (hk : k < 2259)
    (hc : c < min k (2258-k)+1) (hh : h ∈ degs k n C) (hC : 6789 ≤ C) :
    k+c + (∑ s ∈ range 9047, due k c h n C s) = entry k c h n C := by
  obtain ⟨hl,hu,hk'⟩ := degs_iff.mp hh
  have heq : L h n C = n-(6789+C-h) := by
    unfold L U at *
    omega
  rw [number_due, heq]
  unfold entry retain
  unfold U at hu
  rw [heq] at hk'
  omega

theorem all_cost (n C : ℕ) (hC : 6789 ≤ C) :
    basic n C + (∑ s ∈ range 9047, invoice n C s) =
    ∑ k ∈ range 2259, ∑ c ∈ range (min k (2258-k)+1),
      ∑ h ∈ degs k n C, entry k c h n C := by
  unfold basic invoice
  rw [sum_comm (s := range 9047), ← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  rw [sum_comm (s := range 9047), ← sum_add_distrib]
  refine sum_congr rfl fun c hc => ?_
  have hs : raw k n C * (k+c) = ∑ _h ∈ degs k n C, (k+c) := by
    rw [sum_const_nat (m := k+c) (fun _ _ => rfl), degs, Nat.card_Ico, Nat.add_sub_cancel_left]
  rw [hs, sum_comm (s := range 9047), ← sum_add_distrib]
  exact sum_congr rfl fun h hh => complete_entry (mem_range.mp hk) (mem_range.mp hc) hh hC

private theorem sweep_degs (k c C : ℕ) (hC : 6789 ≤ C) :
    (∑ n ∈ range (6789+C+1), ∑ h ∈ degs k n C, entry k c h n C) =
    ∑ i ∈ range (6790-k), ∑ n ∈ Icc (k+i) (6789+C-i), entry k c (k+i) n C := by
  have step (n : ℕ) :
      (∑ h ∈ degs k n C, entry k c h n C) =
      ∑ i ∈ range (6790-k), if n ∈ Icc (k+i) (6789+C-i) then entry k c (k+i) n C else 0 := by
    rw [degs, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext i
    simp only [mem_filter,mem_range,mem_Icc,raw,U,bot]
    omega
  simp_rw [step]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext n
  simp only [mem_filter, mem_Icc, mem_range]
  omega

theorem full_total (C : ℕ) (hC : 6789 ≤ C) :
    (∑ n ∈ range (6789+C+1),
       (basic n C + ∑ s ∈ range 9047, invoice n C s)) = fullSum C := by
  simp_rw [fun n => all_cost n C hC]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun c _ => sweep_degs k c C hC

end Koala6971.TrimBank.Window2421.Fees
end Pack

section Pack
/- Sum the deleted degrees over all possible seed powers, with no rounding loss. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
namespace Koala6971.TrimBank.Window2421.Fees
open Finset
open scoped BigOperators

private theorem triangular (m : ℕ) :
    (∑ i ∈ range (m+1), i) = m*(m+1)/2 := by
  have aux (m : ℕ) : 2 * (∑ i ∈ range (m+1), i) = m*(m+1) := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, mul_add, ih]; ring
  rw [← aux, Nat.mul_div_cancel_left _ (by decide)]

private theorem sum_price (k c C q : ℕ) (hk : k < 2259)
    (hq : q ∈ cutRange k) (hC : 6789 ≤ C) :
    (∑ n ∈ range (6789+C+1), if n ∈ Icc q (q+C) then price k c n C q else 0) =
    (C+1)*(k+c+6789-q)+(q-k)*(q-k+1)/2 := by
  simp only [cutRange,mem_Icc] at hq
  have h1 : (range (6789+C+1)).filter (fun n => n ∈ Icc q (q+C)) = Icc q (q+C) := by
    ext n
    simp only [mem_filter,mem_range,mem_Icc]
    omega
  have h2 : (Icc q (q+C)).filter (fun n => C+k ≤ n) = Ico (C+k) (q+C+1) := by
    ext n
    simp only [mem_filter,mem_Ico,mem_Icc]
    omega
  rw [← sum_filter, h1]
  unfold price
  rw [sum_add_distrib, sum_const_nat (m := k+c+6789-q) (fun _ _ => rfl),
      Nat.card_Icc, show q+C+1-q = C+1 by omega]
  refine congrArg (fun z : ℕ => (C+1)*(k+c+6789-q)+z) ?_
  have h3 (n : ℕ) : n-(C+k) = if C+k ≤ n then n-(C+k) else 0 := by split <;> omega
  conv_lhs => arg 2; ext n; rw [h3]
  rw [← sum_filter,h2,sum_Ico_eq_sum_range,show q+C+1-(C+k) = q-k+1 by omega]
  simp only [Nat.add_sub_cancel_left]
  exact triangular _

theorem trimmed_total (C : ℕ) (hC : 6789 ≤ C) :
    (∑ n ∈ range (6789+C+1), trimAt n C) = trimSum C := by
  unfold trimAt trimOne trimSum
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun q hq => sum_price k c C q (mem_range.mp hk) hq hC

theorem price_identity (C : ℕ) (hC : 6789 ≤ C) :
    (∑ n ∈ range (6789+C+1),
       (posCharge n C + ∑ s ∈ range 9047,
           (lowCharge n C s + upper n C s))) + trimSum C = fullSum C := by
  rw [← trimmed_total C hC, ← full_total C hC, ← sum_add_distrib]
  exact sum_congr rfl fun n _ => price_at n C

#print axioms price_identity
end Koala6971.TrimBank.Window2421.Fees
end Pack

section Pack
/- Specialize the rank bound of each residue block to the clipped common shape. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
namespace Koala6971.TrimBank.Window2421.Fees
open Finset
open scoped BigOperators

def highCharge (n C s : ℕ) : ℕ :=
  ∑ h ∈ Finset.Icc (6789-s) (U n),
    PoleBlock2421.charge 1129 h (L h n C) (9047-s-h)

theorem high_eq (n C s : ℕ) : highCharge n C s = upper n C s := by
  unfold highCharge upper PoleBlock2421.charge due retain
  rfl

theorem pole_price (C : ℕ) (hC : C = 10297 ∨ C = 14433) :
    (∑ n ∈ Finset.range (6789+C+1),
       (posCharge n C + ∑ s ∈ Finset.range 9047,
           (lowCharge n C s + highCharge n C s))) ≤ poleFee C := by
  simp_rw [high_eq]
  have p := price_identity C (by omega)
  rw [totals C hC] at p
  exact (Nat.add_right_cancel p).le

#print axioms pole_price
end Koala6971.TrimBank.Window2421.Fees
end Pack
