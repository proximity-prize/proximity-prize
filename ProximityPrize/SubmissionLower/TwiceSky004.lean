-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.TwiceSky003
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasSlow71 -/
section
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
open MvPolynomial Koala73.Geometry
variable {σ : Type*} [Finite σ]
local notation "R" => MvPolynomial σ K
open Filter
theorem affine_bound (I : Ideal R) {n : ℕ} (hd : dim I ≤ n) :
    ∃ a b : ℕ, ∀ m ≥ a, affineHilbertFunction I m ≤ b * m^n := by
  obtain ⟨b,hb⟩ := exists_nat_gt ((affineHilbertPolynomial I).coeff n)
  have hc : Cap (affineHilbertFunction I) n ((affineHilbertPolynomial I).coeff n) :=
    ⟨_,hd,le_rfl,(eventually_eval_affineHilbertPolynomial I).mono fun _ h => h.ge⟩
  obtain ⟨a,ha⟩ := eventually_atTop.mp (hc.strict hb)
  exact ⟨a,b,fun m hm => by exact_mod_cast (ha m hm).le⟩
theorem contain_finite {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    {A : Submodule K M} [Module.Finite K A] {f : ℕ → Submodule K M} (hf : Monotone f)
    (h : ∀ x, ∃ n, x ∈ f n) : ∃ n, A ≤ f n := by
  obtain ⟨s,hs⟩ := (Submodule.FG.of_finite (N:=A))
  choose e he using h
  refine ⟨s.sup e,?_⟩
  rw [← hs]
  exact Submodule.span_le.mpr fun x hx => hf (le_sup hx) (he x)
omit [Finite σ] in
theorem in_total (A : Submodule K R) [Module.Finite K A] :
    ∃ n : ℕ, A ≤ restrictTotalDegree σ K n := by
  apply contain_finite
  · intro m n h x hx
    rw [mem_restrictTotalDegree] at *
    exact hx.trans h
  · exact fun x => ⟨x.totalDegree,by rw [mem_restrictTotalDegree]⟩
omit [Finite σ] in
theorem power_cap {A : Submodule K R} {n : ℕ} (ha : A ≤ restrictTotalDegree σ K n)
    (m : ℕ) : A^m ≤ restrictTotalDegree σ K (n*m) := by
  intro x hx
  refine Submodule.pow_induction_on_left' A
    (C:=fun i x _ => x ∈ restrictTotalDegree σ K (n*i)) ?_ ?_ ?_ hx
  · intro a
    rw [mem_restrictTotalDegree]
    exact (totalDegree_C a).le.trans (by simp)
  · intro x y i _ _ hx hy
    exact Submodule.add_mem _ hx hy
  · intro x hx i y _ hy
    have h := ha hx
    rw [mem_restrictTotalDegree] at h hy ⊢
    rw [Nat.mul_succ,add_comm]
    exact (totalDegree_mul x y).trans (Nat.add_le_add h hy)
def product (V : ι → Submodule K L) := piece V (fun _ => 1)
theorem product_pow (V : ι → Submodule K L) (m : ℕ) :
    product V ^ m = piece V (fun _ => m) := by simp [piece,product,prod_pow]
theorem col_slow (I : Ideal R) (V : ι → Submodule K R) [∀ i, Module.Finite K (V i)]
    {n : ℕ} (hd : dim I ≤ n) : Slow (fun d => col I (piece V d)) n := by
  have h : Module.Finite K (product V) := finite_piece V _
  obtain ⟨t,ht⟩ := in_total (product V)
  have ht' : product V ≤ restrictTotalDegree σ K (t+1) := by
    intro x hx
    have hh := ht hx
    rw [mem_restrictTotalDegree] at hh ⊢
    exact hh.trans (Nat.le_succ _)
  obtain ⟨a,b,hb⟩ := affine_bound I hd
  refine ⟨a,b*(t+1)^n,?_⟩
  intro m hm
  have he := hb ((t+1)*m) (hm.trans (Nat.le_mul_of_pos_left _ (by omega)))
  rw [mul_pow,← mul_assoc] at he
  have hh : finrank K ((piece V fun _ => m).map (Ideal.Quotient.mkₐ K I).toLinearMap) ≤
      affineHilbertFunction I ((t+1)*m) := by
    rw [← product_pow]
    exact Submodule.finrank_mono (Submodule.map_mono (power_cap ht' m))
  simp only [col]
  exact_mod_cast hh.trans he
theorem col_piece_up [Infinite K] (I : Ideal L) (V : ι → Submodule K L)
    [∀ i, Module.Finite K (V i)] : Up (fun d => col I (piece V d)) := by
  have : Module.Finite K (1 : Submodule K L) :=
    Module.Finite.iff_fg.mpr ⟨{1},by simp [Submodule.one_eq_span]⟩
  simpa only [sheet,mul_one] using col_up V I 1
theorem power_inc (h : (1:L) ∈ A) : Monotone (fun j : ℕ => A^j) := by
  apply monotone_nat_of_le_succ
  intro n x hx
  rw [pow_succ]
  simpa using (Submodule.mul_mem_mul hx h)
theorem power_unit (ha : (1:L) ∈ A) (n : ℕ) : (1:L) ∈ A^n := by
  apply power_inc ha (Nat.zero_le n)
  change (1:L) ∈ A^0
  rw [pow_zero]
  exact Submodule.one_le.mp le_rfl
theorem piece_contains (hv : ∀ i, (1:L) ∈ V i) (d : G ι) : (1:L) ∈ piece V d := by
  suffices ∀ s : Finset ι, (1:L) ∈ (∏ i ∈ s, V i ^ d i : Submodule K L) from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => rw [prod_empty];exact Submodule.one_le.mp le_rfl
  | @insert i s hi ih =>
    rw [prod_insert hi]
    simpa only [one_mul] using Submodule.mul_mem_mul (power_unit (hv i) (d i)) ih
theorem piece_mono (hv : ∀ i, (1:L) ∈ V i) {d e : G ι} (hle : d ≤ e) :
    piece V d ≤ piece V e := by
  have he : d + (e-d) = e := funext fun i => Nat.add_sub_of_le (hle i)
  have h : piece V d ≤ piece V (d+(e-d)) := by
    rw [piece_add]
    intro x hx
    simpa using Submodule.mul_mem_mul hx (piece_contains hv (e-d))
  rwa [he] at h
theorem product_unit (hv : ∀ i, (1:L) ∈ V i) : (1:L) ∈ product V := piece_contains hv _
theorem product_le (hv : ∀ i, (1:L) ∈ V i) (i : ι) : V i ≤ product V := by
  rw [← piece_unit V i]
  apply piece_mono hv
  intro j
  simp [unitAt]; split <;> omega
def Ample (A : Submodule K L) := ∀ B : Submodule K L, Module.Finite K B → ∃ n : ℕ, B ≤ A^n
omit [Finite σ] in
theorem ample_coords {A : Submodule K R} (ha : (1:R) ∈ A) (hv : ∀ i, MvPolynomial.X i ∈ A) :
    Ample A := by
  intro B hb
  apply contain_finite (power_inc ha)
  intro p
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0,?_⟩
    change C a ∈ A^0
    rw [pow_zero]
    exact Submodule.mem_one.mpr ⟨a,rfl⟩
  | add p q h₁ h₂ =>
    obtain ⟨i,hi⟩ := h₁
    obtain ⟨j,hj⟩ := h₂
    exact ⟨max i j,Submodule.add_mem _ (power_inc ha (le_max_left _ _) hi)
      (power_inc ha (le_max_right _ _) hj)⟩
  | mul_X p i h =>
    obtain ⟨j,hj⟩ := h
    refine ⟨j+1,?_⟩
    change p * MvPolynomial.X i ∈ A^(j+1)
    rw [pow_succ]
    exact Submodule.mul_mem_mul hj (hv i)
end Atlas71.Multi
end
end

/- AtlasMove71 -/
section
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
def move (A : Submodule K L) (f : Submodule K L → ℤ) (D : Submodule K L) :=
  f (D*A)-f D
def moves : List (Submodule K L) → (Submodule K L → ℤ) → Submodule K L → ℤ
  | [],f => f
  | A::l,f => moves l (move A f)
theorem moves_append (l r : List (Submodule K L)) (f : Submodule K L → ℤ) :
    moves (l++r) f = moves r (moves l f) := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih => exact ih (move a f)
theorem moves_sub (l : List (Submodule K L)) (f g : Submodule K L → ℤ) :
    moves l (fun d => f d - g d) = fun d => moves l f d - moves l g d := by
  induction l generalizing f g with
  | nil => rfl
  | cons a l ih =>
    rw [moves,show move a (fun d => f d - g d) =
      (fun d => move a f d - move a g d) from funext fun d => by simp only [move];omega,ih]
    rfl
theorem moves_mul (l : List (Submodule K L)) (f : Submodule K L → ℤ) (B : Submodule K L) :
    moves l (fun d => f (d*B)) = fun d => moves l f (d*B) := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    rw [moves,show move a (fun d => f (d*B)) = (fun d => move a f (d*B)) from
      funext fun d => by simp only [move,mul_right_comm d a B],ih]
    rfl
theorem moves_cons (A : Submodule K L) (l : List (Submodule K L)) (f : Submodule K L → ℤ)
    (D : Submodule K L) :
    moves (A::l) f D = moves l f (D*A) - moves l f D := by
  change moves l (fun d => f (d*A)-f d) D = _
  rw [moves_sub,moves_mul]
theorem moves_perm {l r : List (Submodule K L)} (h : l.Perm r) (f : Submodule K L → ℤ) :
    moves l f = moves r f := by
  induction h generalizing f with
  | nil => rfl
  | cons a _ ih => exact ih (move a f)
  | swap a b l =>
    rw [moves,moves,moves,moves]
    congr 1
    funext D
    simp only [move,mul_right_comm D a b]
    omega
  | trans _ _ ih jh => exact (ih f).trans (jh f)
theorem moves_steps (V : ι → Submodule K L) (l : List ι) (f : Submodule K L → ℤ) (B : Submodule K L) :
    steps l (fun d => f (sheet V B d)) = fun d => moves (l.map V) f (sheet V B d) := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
    rw [steps,show step i (fun d => f (sheet V B d)) =
      fun d => move (V i) f (sheet V B d) from funext fun d => by
        simp only [move,step,sheet,piece_add,piece_unit,mul_right_comm (piece V d) (V i) B],ih]
    rfl
theorem moves_piece (V : ι → Submodule K L) (l : List ι) (f : Submodule K L → ℤ) :
    steps l (fun d => f (piece V d)) = fun d => moves (l.map V) f (piece V d) := by
  simpa only [sheet,mul_one] using moves_steps V l f 1
def Good (B : Submodule K L) : Prop := (1:L) ∈ B ∧ Module.Finite K B
def Valid (V : ι → Submodule K L) := (∀ i, Good (V i)) ∧ Ample (product V)
theorem Good.one : Good (1 : Submodule K L) :=
  ⟨Submodule.one_le.mp le_rfl,Module.Finite.iff_fg.mpr ⟨{1},by simp [Submodule.one_eq_span]⟩⟩
theorem Good.mul (ha : Good A) (hb : Good B) : Good (A*B) := by
  have := ha.2
  have := hb.2
  exact ⟨by simpa using Submodule.mul_mem_mul ha.1 hb.1,Module.Finite.iff_fg.mpr
    ((Submodule.FG.of_finite (N:=A)).mul Submodule.FG.of_finite)⟩
theorem Good.pow (ha : Good A) (n : ℕ) : Good (A^n) :=
  ⟨power_unit ha.1 _,Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp ha.2).pow _)⟩
theorem Valid.product_good (h : Valid V) : Good (product V) := by
  have : ∀ i, Module.Finite K (V i) := fun i => (h.1 i).2
  exact ⟨product_unit fun i => (h.1 i).1,finite_piece V _⟩
variable [Infinite K]
theorem moved_increase (I : Ideal L) (hV : Valid V)
    (h : A ≤ B) (ha : Good A) (hb : Good B) (l : List ι) :
    High (fun d => moves (l.map V) (col I) (piece V d*A) ≤
      moves (l.map V) (col I) (piece V d*B)) := by
  have : ∀ i, Module.Finite K (V i) := fun i => (hV.1 i).2
  have := ha.2
  have := hb.2
  have hw := steps_mono V I h l
  rw [moves_steps,moves_steps] at hw
  exact hw
def Fixed (V : ι → Submodule K L) (f : Submodule K L → ℤ) (c : ℤ) :=
  High (fun d => f (piece V d) = c)
theorem fixed_mul (I : Ideal L) (hV : Valid V) (ha : Good A) (l : List ι) {c : ℤ}
    (h : Fixed V (moves (l.map V) (col I)) c) :
    High (fun d => moves (l.map V) (col I) (piece V d * A) = c) := by
  obtain ⟨n,hn⟩ := hV.2 A ha.2
  obtain ⟨u,hu⟩ := moved_increase I hV (Submodule.one_le.mpr ha.1) Good.one ha l
  obtain ⟨v,hv⟩ := moved_increase I hV hn ha (hV.product_good.pow n) l
  obtain ⟨w,hw⟩ := h
  refine ⟨u ⊔ v ⊔ w,?_⟩
  intro d hd
  obtain ⟨huv,hw'⟩ := sup_le_iff.mp hd
  have hlo := hu d (le_trans le_sup_left huv)
  have hhi := hv d (le_trans le_sup_right huv)
  dsimp only at hlo hhi hw
  rw [mul_one,hw d hw'] at hlo
  rw [product_pow,← piece_add,hw (d+fun _ => n) (hw'.trans (fun i => Nat.le_add_right _ _))] at hhi
  exact le_antisymm hhi hlo
end Atlas71.Multi
end
end

/- AtlasMixed71 -/
section
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
open MvPolynomial Koala73.Geometry
variable {σ : Type*} [Finite σ]
local notation "R" => MvPolynomial σ K
def extend (V : ι → Submodule K L) (A : Submodule K L) (i : Option ι) := i.elim A V
theorem piece_extend (V : ι → Submodule K L) (A : Submodule K L) (e : G (Option ι)) :
    piece (extend V A) e = piece V (fun i => e (some i)) * A ^ e none := by
  rw [piece,Fintype.prod_option,mul_comm]
  rfl
variable {U : ι → Submodule K (MvPolynomial σ K)} {I : Ideal (MvPolynomial σ K)} {c : ℤ}
variable [Infinite K]
theorem exists_fixed (I : Ideal R) (hu : ∀ i, Good (U i)) (l : List ι)
    (hd : dim I ≤ l.length) :
    ∃ c : ℤ, Fixed U (moves (l.map U) (col I)) c := by
  have : ∀ i, Module.Finite K (U i) := fun i => (hu i).2
  obtain ⟨c,hc⟩ := (col_piece_up I U).constant (col_slow I U hd) (l:=l) le_rfl
  rw [moves_piece] at hc
  exact ⟨c,hc⟩
theorem fixed_extend {A : Submodule K R} (hu : Valid U) (ha : Good A) (l : List ι)
    (hd : dim I ≤ l.length) (hc : Fixed U (moves (l.map U) (col I)) c) :
    ∃ t : ℕ, ∀ n ≥ t, ∀ m ≥ t, moves (l.map U) (col I) (product U ^ n * A ^ m) = c := by
  have hh : ∀ i, Good (extend U A i) := by rintro (_|i);exact ha; exact hu.1 i
  obtain ⟨b,hb⟩ := exists_fixed I hh (l.map some) (by simpa)
  rw [List.map_map,show extend U A ∘ some = U from rfl] at hb
  obtain ⟨t,ht⟩ := High.uniform hb
  have hh' (n m : ℕ) (hn : t ≤ n) (hm : t ≤ m) :
      moves (l.map U) (col I) (product U ^ n * A ^ m) = b := by
    let e : G (Option ι) := fun o => o.elim m (fun _ => n)
    have h := ht e (by rintro (_|i);exact hm; exact hn)
    rw [product_pow]
    rw [piece_extend] at h
    exact h
  obtain ⟨s,hs⟩ := (fixed_mul I hu (ha.pow t) l hc).uniform
  have he := hs (fun _ => s+t) (fun _ => Nat.le_add_right _ _)
  have he' := hh' (s+t) t (Nat.le_add_left _ _) le_rfl
  rw [product_pow] at he'
  have hbc : b = c := he'.symm.trans he
  exact ⟨t,fun n hn m hm => (hh' n m hn hm).trans hbc⟩
theorem fixed_eq {κ : Type*} [Fintype κ] {W : κ → Submodule K R} {b : ℤ}
    (hu : Valid U) (hw : Valid W) (l : List ι) (r : List κ)
    (he : l.map U = r.map W) (hd : dim I ≤ l.length)
    (hc : Fixed U (moves (l.map U) (col I)) c)
    (hb : Fixed W (moves (r.map W) (col I)) b) : c = b := by
  obtain ⟨t,ht⟩ := fixed_extend hu hw.product_good l hd hc
  have hd' : dim I ≤ r.length := by
    have := congrArg List.length he
    simp at this
    omega
  obtain ⟨s,hs⟩ := fixed_extend hw hu.product_good r hd' hb
  have hl := ht (s+t) (by omega) (s+t) (by omega)
  rw [he,mul_comm] at hl
  exact hl.symm.trans (hs _ (by omega) _ (by omega))
end Atlas71.Multi
end
end

/- AtlasSymbol71 -/
section
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
open MvPolynomial Koala73.Geometry
variable {σ : Type*} [Finite σ]
local notation "R" => MvPolynomial σ K
variable {U : ι → Submodule K (MvPolynomial σ K)} {I J : Ideal (MvPolynomial σ K)}
variable {D E : Submodule K (MvPolynomial σ K)} {l r : List (Submodule K (MvPolynomial σ K))}
variable {n : ℕ}
def ProperList (l : List (Submodule K L)) := ∀ A ∈ l, Good A
theorem list_at {W : ι → Submodule K L} {t : List (Submodule K L)}
    (h : ∀ A ∈ t, ∃ i, W i = A) : ∃ l : List ι, l.map W = t := by
  induction t with
  | nil => exact ⟨[],rfl⟩
  | cons a t ih =>
    obtain ⟨i,rfl⟩ := h a (by simp)
    obtain ⟨l,rfl⟩ := ih (fun x hx => h x (by simp [hx]))
    exact ⟨i::l,rfl⟩
def canon (l : List (Submodule K R)) := extend l.get (restrictTotalDegree σ K 1)
theorem canon_valid (hl : ProperList l) : Valid (canon l) := by
  have hv : ∀ i, Good (canon l i) := by
    rintro (_|i)
    · change Good (restrictTotalDegree σ K 1)
      exact ⟨by simp [mem_restrictTotalDegree],by infer_instance⟩
    · exact hl _ (List.get_mem l i)
  have hu := fun i => (hv i).1
  refine ⟨hv,ample_coords (product_unit hu) (fun j => product_le hu none ?_)⟩
  change MvPolynomial.X j ∈ restrictTotalDegree σ K 1
  simp [mem_restrictTotalDegree]
omit [Finite σ] in
theorem canon_mem (ha : D ∈ l) : ∃ i, canon l i = D := by
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp ha
  exact ⟨some i,hi⟩
def symbol (I : Ideal R) (l : List (Submodule K R)) : ℤ :=
  if h : ∃ c, Fixed (canon l) (moves l (col I)) c then h.choose else 0
variable [Infinite K]
theorem symbol_fixed (hu : Valid U) (he : ∀ D ∈ l, ∃ i, U i = D)
    (hd : dim I ≤ l.length) : Fixed U (moves l (col I)) (symbol I l) := by
  have hl : ProperList l := by
    intro D hD
    obtain ⟨i,rfl⟩ := he D hD
    exact hu.1 i
  obtain ⟨p,hp⟩ := list_at he
  obtain ⟨q,hq⟩ := list_at (W:=canon l) (t:=l) (fun _ h => canon_mem h)
  have hdp : dim I ≤ p.length := by simpa using (show dim I ≤ (p.map U).length by rwa [hp])
  have hdq : dim I ≤ q.length := by simpa using (show dim I ≤ (q.map (canon l)).length by rwa [hq])
  obtain ⟨c,hc⟩ := exists_fixed I hu.1 p hdp
  have hQ := exists_fixed I (canon_valid hl).1 q hdq
  rw [hq] at hQ
  rw [symbol,dif_pos hQ]
  have hb : c = hQ.choose := fixed_eq hu (canon_valid hl) p q (hp.trans hq.symm)
    hdp hc (by rw [hq];exact hQ.choose_spec)
  rwa [hp,hb] at hc
theorem symbol_value {c : ℤ} (hu : Valid U) (he : ∀ D ∈ l, ∃ i, U i = D)
    (hd : dim I ≤ l.length) (h : Fixed U (moves l (col I)) c) :
    symbol I l = c := by
  obtain ⟨t,ht⟩ := symbol_fixed hu he hd
  obtain ⟨s,hs⟩ := h
  exact (ht (t ⊔ s) le_sup_left).symm.trans (hs _ le_sup_right)
end Atlas71.Multi
end
end

/- AtlasSymbolLaw71 -/
section
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
open MvPolynomial Koala73.Geometry
variable {σ : Type*} [Finite σ]
local notation "R" => MvPolynomial σ K
variable {U : ι → Submodule K (MvPolynomial σ K)} {I J : Ideal (MvPolynomial σ K)}
variable {D E : Submodule K (MvPolynomial σ K)} {l r : List (Submodule K (MvPolynomial σ K))}
variable {n : ℕ}
omit [Fintype ι] in
theorem High.use {P : G ι → Prop} (h : High P) : ∃ d, P d :=
  let ⟨d,hd⟩ := h
  ⟨d,hd d le_rfl⟩
omit [Fintype ι] in
theorem High.both {P Q : G ι → Prop} (p : High P) (q : High Q) : High (fun d => P d ∧ Q d) := by
  obtain ⟨u,hu⟩ := p
  obtain ⟨v,hv⟩ := q
  exact ⟨u⊔v,fun d hd => ⟨hu d (le_sup_left.trans hd),hv d (le_sup_right.trans hd)⟩⟩
omit [Fintype ι] in
theorem High.mp {P Q : G ι → Prop} (p : High P) (h : ∀ d, P d → Q d) : High Q := by
  obtain ⟨u,hu⟩ := p
  exact ⟨u,fun d hd => h d (hu d hd)⟩
theorem ProperList.cons {t : List (Submodule K L)} (h : ProperList t) (ha : Good A) :
    ProperList (A::t) := by
  intro B hb
  rcases List.mem_cons.mp hb with rfl|hh
  · exact ha
  · exact h B hh
variable [Infinite K]
theorem eval_symbol (hu : Valid U) (he : ∀ D ∈ l, ∃ i, U i = D)
    (hd : dim I ≤ l.length) (hD : Good D) :
    High (fun d => moves l (col I) (piece U d * D) = symbol I l) := by
  obtain ⟨p,rfl⟩ := list_at he
  exact fixed_mul I hu hD p (symbol_fixed hu he hd)
theorem symbol_lower (hl : ProperList l) (hd : dim I ≤ l.length) : 0 ≤ symbol I l := by
  let V := canon l
  have hv : Valid V := canon_valid hl
  have : ∀ i, Module.Finite K (V i) := fun i => (hv.1 i).2
  have he : ∀ D ∈ l, ∃ i, V i = D := fun _ h => canon_mem h
  obtain ⟨p,hp⟩ := list_at he
  have hw := col_piece_up I V p
  rw [moves_piece,hp] at hw
  obtain ⟨d,h₁,h₂⟩ := (hw.both (symbol_fixed hv he hd)).use
  exact h₁.trans_eq h₂
theorem symbol_drop (hl : ProperList l) (hd : dim I < l.length) : symbol I l = 0 := by
  let V := canon l
  have hv : Valid V := canon_valid hl
  have : ∀ i, Module.Finite K (V i) := fun i => (hv.1 i).2
  have he : ∀ D ∈ l, ∃ i, V i = D := fun _ h => canon_mem h
  obtain ⟨p,hp⟩ := list_at he
  have hh : dim I < p.length := by simpa only [List.length_map] using
    (show dim I < (p.map V).length by rwa [hp])
  have hz := (col_piece_up I V).zero (col_slow I V le_rfl) hh
  rw [moves_piece,hp] at hz
  exact symbol_value hv he hd.le hz
theorem symbol_perm (hl : ProperList l) (hd : dim I ≤ l.length) (h : l.Perm r) :
    symbol I l = symbol I r := by
  have hv := canon_valid hl
  have hs := symbol_fixed hv (l:=r) (fun D hD => canon_mem (h.mem_iff.mpr hD))
    (hd.trans_eq h.length_eq)
  rw [← moves_perm h] at hs
  exact symbol_value hv (fun _ h => canon_mem h) hd hs
theorem symbol_mono (hl : ProperList l) (hd : dim I ≤ l.length+1)
    (hD : Good D) (hE : Good E) (hle : D ≤ E) :
    symbol I (D::l) ≤ symbol I (E::l) := by
  let V := canon (D::E::l)
  have hv : Valid V := canon_valid ((hl.cons hE).cons hD)
  have he : ∀ A ∈ D::E::l, ∃ i, V i = A := fun _ h => canon_mem h
  obtain ⟨p,hp⟩ := list_at (t:=l) (W:=V) (fun A h => he A (by simp [h]))
  have h₁ := symbol_fixed hv (l:=D::l) (I:=I) (fun A h => he A (by simp at h ⊢; tauto)) hd
  have h₂ := symbol_fixed hv (l:=E::l) (I:=I) (fun A h => he A (by simp at h ⊢; tauto)) hd
  have h₃ := moved_increase I hv hle hD hE p
  rw [hp] at h₃
  obtain ⟨d,ha,hb,hc⟩ := (h₃.both (High.both h₁ h₂)).use
  rw [moves_cons] at hb hc
  rw [← hb,← hc]
  omega
theorem symbol_mul (hl : ProperList l) (hd : dim I ≤ l.length+1)
    (hD : Good D) (hE : Good E) :
    symbol I ((D*E)::l) = symbol I (D::l) + symbol I (E::l) := by
  let V := canon ((D*E)::D::E::l)
  have hv : Valid V := canon_valid (((hl.cons hE).cons hD).cons (hD.mul hE))
  have he : ∀ A ∈ (D*E)::D::E::l, ∃ i, V i = A := fun _ h => canon_mem h
  have h₁ := symbol_fixed hv (l:=(D*E)::l) (I:=I) (fun A h => he A (by simp at h ⊢; tauto)) hd
  have h₂ := symbol_fixed hv (l:=D::l) (I:=I) (fun A h => he A (by simp at h ⊢; tauto)) hd
  have h₃ := eval_symbol hv (l:=E::l) (I:=I) (fun A h => he A (by simp at h ⊢; tauto)) hd hD
  obtain ⟨d,ha,hb,hc⟩ := (High.both h₁ (High.both h₂ h₃)).use
  rw [moves_cons] at ha hb hc
  rw [← ha,← hb,← hc,mul_assoc]
  omega
theorem symbol_pow (hl : ProperList l) (hd : dim I ≤ l.length+1)
    (hD : Good D) (b : ℕ) :
    symbol I ((D^b)::l) = (b:ℤ) * symbol I (D::l) := by
  induction b with
  | zero =>
    have h := symbol_mul hl hd Good.one hD
    rw [one_mul] at h
    rw [pow_zero,Nat.cast_zero,zero_mul]
    omega
  | succ b ih =>
    rw [pow_succ,symbol_mul hl hd (hD.pow b) hD,ih,Nat.cast_succ,add_mul,one_mul]
end Atlas71.Multi
end
end

/- AtlasTangent71 -/
section
set_option maxHeartbeats 750000
noncomputable section
namespace Atlas71
open Koala73.Geometry MvPolynomial Finset Module
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
local notation "M" => idealOfVars σ k
variable {I J : Ideal (MvPolynomial σ k)} {f g : MvPolynomial σ k} {n : ℕ}
@[simp] theorem thick_at_zero (n : ℕ) : thick (0 : σ → k) n = M ^ n := by
  have h : around (0 : σ → k) = AlgHom.id _ _ := by ext; simp [around]
  rw [thick,h]
  rfl
theorem symbol_mul_X (f : R) (i : σ) (n : ℕ) :
    homogeneousComponent (n+1) (f * MvPolynomial.X i) = homogeneousComponent n f * MvPolynomial.X i := by
  ext d
  rw [coeff_homogeneousComponent,coeff_mul_X',coeff_mul_X']
  split_ifs with hd hi hj
  all_goals try rfl
  all_goals
    have he : Finsupp.single i 1 ≤ d := by
      rw [Finsupp.single_le_iff]
      exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by assumption))
    have hh := congrArg Finsupp.degree (tsub_add_cancel_of_le he)
    simp only [map_add,Finsupp.degree_single] at hh
    rw [coeff_homogeneousComponent]
    split <;> first | rfl | omega
def Front (I : Ideal R) (f : R) : Prop :=
  ∀ n, homogeneousComponent n f ∈ I ⊔ M ^ (n+1)
theorem Front.add (h : Front I f) (h' : Front I g) : Front I (f+g) := by
  intro n
  rw [map_add]
  exact Ideal.add_mem _ (h n) (h' n)
theorem Front.mul_X (h : Front I f) (i : σ) : Front I (f * MvPolynomial.X i) := by
  intro n
  cases n with
  | zero =>
    rw [homogeneousComponent_zero,← constantCoeff_eq,map_mul,constantCoeff_X,mul_zero,map_zero]
    exact Ideal.zero_mem _
  | succ n =>
    rw [symbol_mul_X]
    obtain ⟨p,hp,q,hq,he⟩ := Submodule.mem_sup.mp (h n)
    rw [← he,add_mul,pow_succ _ (n+1)]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (I.mul_mem_right _ hp))
      (Ideal.mem_sup_right (Ideal.mul_mem_mul hq (show MvPolynomial.X i ∈ M from Ideal.subset_span ⟨i,rfl⟩)))
theorem Front.mul (h : Front I f) (g : R) : Front I (g*f) := by
  induction g using MvPolynomial.induction_on with
  | C a =>
    intro n
    rw [homogeneousComponent_C_mul]
    exact Ideal.mul_mem_left _ _ (h n)
  | add p q hp hq => rw [add_mul]; exact hp.add hq
  | mul_X p i hp => rw [mul_right_comm]; exact hp.mul_X i
def tangent (I : Ideal R) : Ideal R where
  carrier := {f | Front I f}
  zero_mem' := by change Front I 0; intro n; simp
  add_mem' := fun ha hb => Front.add ha hb
  smul_mem' := fun g _ h => Front.mul h g
theorem symbol_lower (h : f ∈ M ^ (n+1)) {d : ℕ} (hd : d ≤ n) :
    homogeneousComponent d f = 0 := by
  ext a
  rw [coeff_homogeneousComponent]
  change _ = (0 : k)
  split
  · exact (mem_pow_idealOfVars_iff' _ _).mp h _ (by omega)
  · rfl
theorem symbol_lift (h : f ∈ M ^ n) :
    f - homogeneousComponent n f ∈ M ^ (n+1) := by
  apply (mem_pow_idealOfVars_iff' _ _).mpr
  intro e he
  rw [coeff_sub,coeff_homogeneousComponent]
  split
  · exact sub_self _
  · rw [(mem_pow_idealOfVars_iff' _ _).mp h _ (by omega),sub_zero]
theorem front_symbol {d : ℕ} (h : homogeneousComponent d f ∈ I ⊔ M ^ (d+1)) :
    homogeneousComponent d f ∈ tangent I := by
  intro n
  by_cases he : d = n
  · subst n
    rwa [show homogeneousComponent d (homogeneousComponent d f) = homogeneousComponent d f
      from by ext; simp [coeff_homogeneousComponent] <;> tauto]
  · rw [show homogeneousComponent n (homogeneousComponent d f) = 0 from by
      ext e; simp [coeff_homogeneousComponent]; omega]
    exact Ideal.zero_mem _
theorem symbol_mod (h : f ∈ I ⊔ M ^ (n+1)) {d : ℕ} (hd : d ≤ n) :
    ∃ p ∈ I, homogeneousComponent d f = homogeneousComponent d p := by
  obtain ⟨p,hp,q,hq,rfl⟩ := Submodule.mem_sup.mp h
  exact ⟨p,hp,by rw [map_add,symbol_lower hq hd,add_zero]⟩
theorem tangent_kernel (h : f ∈ M ^ n) :
    f ∈ I ⊔ M ^ (n+1) ↔ f ∈ tangent I ⊔ M ^ (n+1) := by
  have hs := symbol_lift h
  constructor
  · intro hf
    have hh := (I ⊔ M ^ (n+1)).sub_mem hf (Ideal.mem_sup_right hs)
    rw [sub_sub_cancel] at hh
    exact Submodule.mem_sup.mpr ⟨_,front_symbol hh,_,hs,add_sub_cancel _ _⟩
  · intro hf
    obtain ⟨p,hp,he⟩ := symbol_mod hf le_rfl
    have hh : homogeneousComponent n f ∈ I ⊔ M ^ (n+1) := he.symm ▸ (show Front I p from hp) n
    simpa using Ideal.add_mem _ hh (Ideal.mem_sup_right hs)
theorem tangent_closed (h : f ∈ tangent I ⊔ M ^ (n+1)) (hd : f.totalDegree ≤ n) :
    f ∈ tangent I := by
  rw [← sum_homogeneousComponent f]
  apply Ideal.sum_mem
  intro i hi
  have hi' := Finset.mem_range.mp hi
  obtain ⟨p,hp,he⟩ := symbol_mod (d:=i) h (by omega)
  rw [he]
  exact front_symbol ((show Front I p from hp) i)
end Atlas71
end
end

/- AtlasGerm71 -/
section
set_option maxHeartbeats 750000
noncomputable section
namespace Atlas71
open Koala73.Geometry MvPolynomial Finset Module
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
local notation "M" => idealOfVars σ k
variable {I J : Ideal (MvPolynomial σ k)} {f g : MvPolynomial σ k} {n : ℕ}
variable [Finite σ]
def fibre (I : Ideal R) (n : ℕ) :=
  (Ideal.Quotient.mkₐ k (I ⊔ M ^ (n+1))).toLinearMap.domRestrict ((M ^ n : Ideal R).restrictScalars k)
theorem fibre_rank (I : Ideal R) (n : ℕ) :
    finrank k (R ⧸ (I ⊔ M ^ n)) + finrank k (LinearMap.range (fibre I n)) =
      finrank k (R ⧸ (I ⊔ M ^ (n+1))) := by
  have h : I ⊔ M ^ (n+1) ≤ I ⊔ M ^ n :=
    sup_le_sup_left (Ideal.pow_le_pow_right (by omega)) _
  have ht : Module.Finite k (R ⧸ (I ⊔ M ^ (n+1))) := by
    rw [← thick_at_zero]
    infer_instance
  let F := (Ideal.Quotient.factorₐ k h).toLinearMap
  have hs : Function.Surjective F := Ideal.Quotient.factor_surjective h
  have hk : LinearMap.ker F = LinearMap.range (fibre I n) := by
    ext x
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [LinearMap.mem_ker]
    change Ideal.Quotient.mk _ p = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro hp
      obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hp
      refine ⟨⟨b,hb⟩,?_⟩
      rw [map_add,Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left ha),zero_add]
      rfl
    · rintro ⟨⟨q,hq⟩,he⟩
      change Ideal.Quotient.mk _ q = Ideal.Quotient.mk _ p at he
      rw [Ideal.Quotient.eq] at he
      have hx : q ∈ I ⊔ M ^ n := Ideal.mem_sup_right hq
      simpa using (I ⊔ M ^ n).sub_mem hx (h he)
  have hf := F.finrank_range_add_finrank_ker
  rwa [hk,LinearMap.range_eq_top.mpr hs,finrank_top] at hf
omit [Finite σ] in
theorem fibre_same (I : Ideal R) (n : ℕ) :
    finrank k (LinearMap.range (fibre I n)) =
      finrank k (LinearMap.range (fibre (tangent I) n)) := by
  have hk : LinearMap.ker (fibre I n) = LinearMap.ker (fibre (tangent I) n) := by
    ext p
    simp only [LinearMap.mem_ker,fibre,LinearMap.domRestrict_apply,AlgHom.toLinearMap_apply,
      Ideal.Quotient.mkₐ_eq_mk,Ideal.Quotient.eq_zero_iff_mem]
    exact tangent_kernel p.property
  rw [← (fibre I n).quotKerEquivRange.finrank_eq,
    ← (fibre (tangent I) n).quotKerEquivRange.finrank_eq,hk]
theorem tangent_size (I : Ideal R) (n : ℕ) : localSize I 0 n = localSize (tangent I) 0 n := by
  suffices ∀ j : ℕ, finrank k (R ⧸ (I ⊔ M ^ j)) = finrank k (R ⧸ (tangent I ⊔ M ^ j)) by
    rw [localSize,localSize,thick_at_zero]
    exact this (n+1)
  intro j
  induction j with
  | zero => rw [pow_zero,Ideal.one_eq_top,sup_top_eq,sup_top_eq]
  | succ j ih => rw [← fibre_rank,← fibre_rank,ih,fibre_same]
theorem germ_hilbert (I : Ideal R) (n : ℕ) :
    localSize I 0 n = affineHilbertFunction (tangent I) n := by
  rw [tangent_size,localSize,thick_at_zero]
  let h : tangent I ≤ tangent I ⊔ M ^ (n+1) := le_sup_left
  let F := (Ideal.Quotient.factorₐ k h).toLinearMap.domRestrict (quotientDegreeLE (tangent I) n)
  have inj : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    rintro ⟨p,hp⟩ he
    obtain ⟨a,ha,rfl⟩ := mem_quotientDegreeLE.mp hp
    change Ideal.Quotient.mk (tangent I ⊔ M ^ (n+1)) a = 0 at he
    apply Subtype.ext
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (tangent_closed (Ideal.Quotient.eq_zero_iff_mem.mp he) ha)
  have surj : Function.Surjective F := by
    intro y
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨b,hb,he⟩ := low_part a n
    exact ⟨⟨Ideal.Quotient.mk _ b,mk_mem_quotientDegreeLE hb⟩,
      (Ideal.Quotient.eq.mpr (Ideal.mem_sup_right he)).symm⟩
  exact (LinearEquiv.ofBijective F ⟨inj,surj⟩).symm.finrank_eq
end Atlas71
end
end

/- AtlasMultiplicity71 -/
section
set_option maxHeartbeats 750000
noncomputable section
namespace Atlas71
open Koala73.Geometry MvPolynomial Finset Module
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
local notation "M" => idealOfVars σ k
variable {I J : Ideal (MvPolynomial σ k)} {f g : MvPolynomial σ k} {n : ℕ}
open Filter
variable [Finite σ]
def cost (I : Ideal R) (n : ℕ) : ℚ :=
  n.factorial * (affineHilbertPolynomial I).coeff n
def localCost (I : Ideal R) (n : ℕ) : ℚ := cost (tangent I) n
theorem cost_nonneg (I : Ideal R) (n : ℕ) (hd : dim I ≤ n) : 0 ≤ cost I n :=
  mul_nonneg (Nat.cast_nonneg _) (hp_nonneg n I hd)
theorem cost_drop (hd : dim I < n) : cost I n = 0 := by
  rw [cost,Polynomial.coeff_eq_zero_of_natDegree_lt hd,mul_zero]
theorem cost_pos (hi : I ≠ ⊤) : 0 < cost I (dim I) :=
  mul_pos (by exact_mod_cast Nat.factorial_pos _) (leadingCoeff_affineHilbertPolynomial_pos hi)
theorem cost_at_dim (I : Ideal R) : cost I (dim I) = affineDegree I := rfl
theorem cost_decompose (g : R) (hi : dim I ≤ n) :
    cost (I ⊔ Ideal.span {g}) n + cost (I.colon {g}) n ≤ cost I n := by
  rw [cost,cost,cost,← mul_add]
  exact mul_le_mul_of_nonneg_left (hp_step n I g hi) (Nat.cast_nonneg _)
theorem germ_eventual (I : Ideal R) :
    ∀ᶠ m : ℕ in atTop, (affineHilbertPolynomial (tangent I)).eval (m:ℚ) = localSize I 0 m := by
  simp_rw [germ_hilbert]
  exact eventually_eval_affineHilbertPolynomial _
theorem localCost_add {A B : Ideal R} (ha : dim (tangent A) ≤ n) (hb : dim (tangent B) ≤ n)
    (h : ∀ m, localSize I 0 m ≤ localSize A 0 m + localSize B 0 m) :
    dim (tangent I) ≤ n ∧ localCost I n ≤ localCost A n + localCost B n := by
  let Q := affineHilbertPolynomial (tangent A) + affineHilbertPolynomial (tangent B)
  have hq : Q.natDegree ≤ n := Polynomial.natDegree_add_le_of_degree_le ha hb
  have he : ∀ᶠ m : ℕ in atTop, (affineHilbertPolynomial (tangent I)).eval (m:ℚ) ≤ Q.eval (m:ℚ) := by
    filter_upwards [germ_eventual I,germ_eventual A,germ_eventual B] with m hi hj hk
    rw [hi,show Q = _ + _ from rfl,Polynomial.eval_add,hj,hk]
    exact_mod_cast h m
  have hd := (Polynomial.natDegree_le_of_eventually_eval_natCast_le
    (eventually_eval_affineHilbertPolynomial_nonneg (tangent I)) he).1.trans hq
  refine ⟨hd,?_⟩
  simp only [localCost,cost,← mul_add,← Polynomial.coeff_add]
  exact mul_le_mul_of_nonneg_left
    (Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le hd hq he)
    (Nat.cast_nonneg _)
theorem localCost_cut (t : ℕ) (hg : g ∈ thick 0 t)
    (hi : dim (tangent I) ≤ n+1) (hj : dim (tangent (I ⊔ Ideal.span {g})) ≤ n) :
    (t:ℚ) * localCost I (n+1) ≤ localCost (I ⊔ Ideal.span {g}) n := by
  rcases hi.lt_or_eq with hl|he
  · rw [localCost,cost_drop hl,mul_zero]
    exact cost_nonneg _ _ hj
  let J := I ⊔ Ideal.span {g}
  let P := affineHilbertPolynomial (tangent I)
  have hd : P.natDegree = n+1 := he
  have hq : (Polynomial.backwardDifference (t:ℚ) P).natDegree ≤ n :=
    (Polynomial.natDegree_backwardDifference_le _ _).trans (by omega)
  have hh : (Polynomial.backwardDifference (t:ℚ) P).coeff n ≤
      (affineHilbertPolynomial (tangent J)).coeff n := by
    apply Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le hq hj
    obtain ⟨k,hk⟩ := eventually_atTop.mp (germ_eventual I)
    filter_upwards [germ_eventual J,eventually_ge_atTop (k+t)] with m hm hmt
    rw [hm,Polynomial.eval_backwardDifference,← Nat.cast_sub (by omega : t ≤ m),
      show P = _ from rfl,hk m (by omega),hk (m-t) (by omega),sub_le_iff_le_add]
    have hl := local_step I I g 0 (m-t) t Ideal.le_colon hg
    rw [Nat.sub_add_cancel (by omega)] at hl
    exact_mod_cast hl
  have hc := Polynomial.coeff_backwardDifference_natDegree_sub_one (t:ℚ) P
  rw [hd,Nat.add_sub_cancel] at hc
  rw [hc,Polynomial.leadingCoeff,hd] at hh
  unfold localCost cost
  rw [Nat.factorial_succ]
  push_cast
  have h := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℚ) n.factorial)
  dsimp [P,J] at h
  push_cast at h
  linarith only [h]
end Atlas71
end
end

/- AtlasStrata71 -/
section
set_option maxHeartbeats 750000
noncomputable section
namespace Atlas71
open Koala73.Geometry MvPolynomial Finset Module
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
local notation "M" => idealOfVars σ k
variable {I J : Ideal (MvPolynomial σ k)} {f g : MvPolynomial σ k} {n : ℕ}
variable [Finite σ]
theorem dim_anti (h : I ≤ J) : dim J ≤ dim I :=
  natDegree_affineHilbertPolynomial_le_of_le h
theorem dim_cut (hi : I.IsPrime) (hg : g ∉ I) :
    dim (I ⊔ Ideal.span {g}) ≤ dim I - 1 :=
  (principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime hi hg le_rfl).1
theorem dim_strict (hi : I.IsPrime) (h : I < J) (hj : J ≠ ⊤) : dim J < dim I := by
  obtain ⟨g,hg,hn⟩ := SetLike.exists_of_lt h
  have hc : I ⊔ Ideal.span {g} ≤ J := sup_le h.le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hg))
  have hd := dim_cut hi hn
  have hh := dim_anti hc
  by_contra! hl
  have h0 : dim I = 0 := by omega
  have hei : dim (I ⊔ Ideal.span {g}) = 0 := by omega
  have hpos := leadingCoeff_affineHilbertPolynomial_pos (ne_top_of_le_ne_top hj hc)
  rw [Polynomial.leadingCoeff,show (affineHilbertPolynomial (I ⊔ Ideal.span {g})).natDegree = 0
    from hei] at hpos
  have he := (principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
    hi hn le_rfl).2
  rw [show (affineHilbertPolynomial I).natDegree = 0 from h0,
    Nat.zero_sub,Nat.cast_zero,mul_zero,zero_mul] at he
  exact (not_le.mpr hpos) he
theorem prime_eq_of_dim (hi : I.IsPrime) (hj : J ≠ ⊤) (h : I ≤ J) (hd : dim I ≤ dim J) :
    I = J := eq_of_le_of_not_lt h (fun hl => not_le_of_gt (dim_strict hi hl hj) hd)
omit [Finite σ] in
theorem split_ideal (ht : I ≠ ⊤) (hi : ¬ I.IsPrime) :
    ∃ g : R, I < I ⊔ Ideal.span {g} ∧ I < I.colon {g} := by
  have he : ∃ f g : R, f*g ∈ I ∧ f ∉ I ∧ g ∉ I := by
    by_contra! h
    exact hi ⟨ht,fun {f g} hm => or_iff_not_imp_left.mpr (h f g hm)⟩
  obtain ⟨f,g,hfg,hf,hg⟩ := he
  exact ⟨g,lt_of_le_not_ge le_sup_left
    (fun h => hg (h (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))),
    lt_of_le_not_ge Ideal.le_colon
    (fun h => hf (h (Submodule.mem_colon_singleton.mpr hfg)))⟩
omit [Finite σ] in
theorem split_prime (h : I ≤ J) (hj : J.IsPrime) (g : R) :
    I ⊔ Ideal.span {g} ≤ J ∨ I.colon {g} ≤ J := by
  by_cases hg : g ∈ J
  · exact .inl (sup_le h (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hg)))
  right
  intro f hf
  exact (hj.mem_or_mem (h (Submodule.mem_colon_singleton.mp hf : f*g ∈ I))).resolve_right hg
theorem cost_principal (hi : I.IsPrime) (hg : g ∉ I) (hd : dim I = n+1) {b : ℕ}
    (hb : g.totalDegree ≤ b) : cost (I ⊔ Ideal.span {g}) n ≤ b * cost I (n+1) := by
  have he := (principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime hi hg hb).2
  rw [Polynomial.leadingCoeff,show (affineHilbertPolynomial I).natDegree = n+1 from hd,
    Nat.add_sub_cancel] at he
  rw [cost,cost,Nat.factorial_succ]
  have h := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℚ) n.factorial)
  push_cast at h ⊢
  linarith only [h]
end Atlas71
end
end

/- AtlasTests71 -/
section
set_option maxHeartbeats 750000
noncomputable section
namespace Atlas71
open Koala73.Geometry MvPolynomial Finset Module
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
local notation "M" => idealOfVars σ k
variable {I J : Ideal (MvPolynomial σ k)} {f g : MvPolynomial σ k} {n : ℕ}
open Filter
structure JetTest (σ k : Type*) [Field k] [Finite σ] where
  center : Ideal (MvPolynomial σ k)
  prime : center.IsPrime
  extra : ℕ
  rank : Ideal (MvPolynomial σ k) → ℕ → ℕ
  poly : Ideal (MvPolynomial σ k) → Polynomial ℚ
  formula : ∀ I, ∀ᶠ m : ℕ in atTop, (poly I).eval (m:ℚ) = rank I m
  base : (poly center).natDegree ≤ dim center + extra
  off : ∀ I, ¬ I ≤ center → poly I = 0
  split : ∀ I g m, rank I m ≤ rank (I ⊔ Ideal.span {g}) m + rank (I.colon {g}) m
  order : MvPolynomial σ k → ℕ → Prop
  first : ∀ g ∈ center, order g 1
  cut : ∀ I g t, order g t → ∀ m,
    rank I (m+t) ≤ rank (I ⊔ Ideal.span {g}) (m+t) + rank I m
variable [Finite σ] (T : JetTest σ k)
theorem JetTest.positive (I : Ideal R) :
    ∀ᶠ m : ℕ in atTop, 0 ≤ (T.poly I).eval (m:ℚ) := by
  filter_upwards [T.formula I] with m hm
  rw [hm]
  exact Nat.cast_nonneg _
theorem JetTest.split_eval (I : Ideal R) (g : R) :
    ∀ᶠ m : ℕ in atTop, (T.poly I).eval (m:ℚ) ≤
      (T.poly (I ⊔ Ideal.span {g}) + T.poly (I.colon {g})).eval (m:ℚ) := by
  filter_upwards [T.formula I,T.formula (I ⊔ Ideal.span {g}),T.formula (I.colon {g})]
    with m hi hj hk
  rw [hi,Polynomial.eval_add,hj,hk]
  exact_mod_cast T.split I g m
theorem JetTest.cut_eval (I : Ideal R) {g : R} {t : ℕ} (hg : T.order g t) :
    ∀ᶠ m : ℕ in atTop, (Polynomial.backwardDifference (t:ℚ) (T.poly I)).eval (m:ℚ) ≤
      (T.poly (I ⊔ Ideal.span {g})).eval (m:ℚ) := by
  obtain ⟨r,hr⟩ := eventually_atTop.mp (T.formula I)
  filter_upwards [T.formula (I ⊔ Ideal.span {g}),eventually_ge_atTop (r+t)] with m hm hmt
  rw [hm,Polynomial.eval_backwardDifference,← Nat.cast_sub (by omega : t ≤ m),
    hr m (by omega),hr (m-t) (by omega),sub_le_iff_le_add]
  have hl := T.cut I g t hg (m-t)
  rw [Nat.sub_add_cancel (by omega)] at hl
  exact_mod_cast hl
theorem JetTest.dimension (I : Ideal R) : (T.poly I).natDegree ≤ dim I + T.extra := by
  induction I using WellFounded.induction (wellFounded_gt (α := Ideal R)) with
  | h I ih =>
    by_cases hc : I ≤ T.center
    case neg => rw [T.off I hc]; simp
    rcases hc.eq_or_lt with rfl|hl
    · exact T.base
    by_cases hp : I.IsPrime
    · obtain ⟨g,hg,hn⟩ := IsConcreteLE.exists_of_lt hl
      have hi : I < I ⊔ Ideal.span {g} := lt_of_le_not_ge le_sup_left
        (fun h => hn (h (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))))
      have ha := ih _ hi
      have hb := dim_strict hp hl T.prime.ne_top
      have hd := dim_cut hp hn
      by_contra! hu
      have he := Polynomial.natDegree_backwardDifference_eq_and_leadingCoeff_of_ne_zero
        (P:=T.poly I) (by norm_num : (1:ℚ) ≠ 0) (by omega)
      have hne : T.poly I ≠ 0 := by intro h; rw [h] at hu; simp at hu
      have hpos := Polynomial.leadingCoeff_nonneg_of_eventually_eval_natCast_nonneg (T.positive I)
      have hval : 0 < (Polynomial.backwardDifference (1:ℚ) (T.poly I)).leadingCoeff := by
        rw [he.2]
        have h₀ := lt_of_le_of_ne hpos (Polynomial.leadingCoeff_ne_zero.mpr hne).symm
        have h₁ : 0 < (T.poly I).natDegree := by omega
        positivity
      have heval := T.cut_eval I (T.first g hg)
      rw [Nat.cast_one] at heval
      have hlt : (T.poly (I ⊔ Ideal.span {g})).natDegree <
          (Polynomial.backwardDifference (1:ℚ) (T.poly I)).natDegree := by rw [he.1]; omega
      have hb' := Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le
        le_rfl hlt.le heval
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt] at hb'
      exact hval.not_ge hb'
    · obtain ⟨g,hg,hf⟩ := split_ideal (ne_top_of_le_ne_top T.prime.ne_top hl.le) hp
      exact (Polynomial.natDegree_le_of_eventually_eval_natCast_le (T.positive I)
        (T.split_eval I g)).1.trans (Polynomial.natDegree_add_le_of_degree_le
          ((ih _ hg).trans (Nat.add_le_add_right (dim_anti hg.le) _))
          ((ih _ hf).trans (Nat.add_le_add_right (dim_anti hf.le) _)))
def JetTest.mass (d : ℕ) (I : Ideal R) : ℚ :=
  (d + T.extra).factorial * (T.poly I).coeff (d + T.extra)
theorem JetTest.nonneg (hd : dim I ≤ n) : 0 ≤ T.mass n I :=
  mul_nonneg (Nat.cast_nonneg _) (Polynomial.coeff_nonneg_of_natDegree_le_of_eventually_eval_natCast_nonneg
    ((T.dimension I).trans (Nat.add_le_add_right hd _)) (T.positive I))
theorem JetTest.below (hd : dim I < n) : T.mass n I = 0 := by
  rw [mass,Polynomial.coeff_eq_zero_of_natDegree_lt
    ((T.dimension I).trans_lt (Nat.add_lt_add_right hd _)),mul_zero]
theorem JetTest.away (h : ¬ I ≤ T.center) : T.mass n I = 0 := by
  simp [mass,T.off I h]
theorem JetTest.split_mass (g : R) (hd : dim I ≤ n) :
    T.mass n I ≤ T.mass n (I ⊔ Ideal.span {g}) + T.mass n (I.colon {g}) := by
  have ha := (T.dimension (I ⊔ Ideal.span {g})).trans (Nat.add_le_add_right
    ((dim_anti le_sup_left).trans hd) T.extra)
  have hb := (T.dimension (I.colon {g})).trans (Nat.add_le_add_right
    ((dim_anti Ideal.le_colon).trans hd) T.extra)
  simp only [mass,← mul_add,← Polynomial.coeff_add]
  exact mul_le_mul_of_nonneg_left
    (Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le
      ((T.dimension I).trans (Nat.add_le_add_right hd _))
      (Polynomial.natDegree_add_le_of_degree_le ha hb) (T.split_eval I g))
    (Nat.cast_nonneg _)
theorem JetTest.cut_mass {t : ℕ} (hg : T.order g t)
    (hi : dim I ≤ n+1) (hj : dim (I ⊔ Ideal.span {g}) ≤ n) :
    (t:ℚ) * T.mass (n+1) I ≤ T.mass n (I ⊔ Ideal.span {g}) := by
  have hd := (T.dimension I).trans (Nat.add_le_add_right hi T.extra)
  have hd' := (T.dimension (I ⊔ Ideal.span {g})).trans (Nat.add_le_add_right hj T.extra)
  rcases hd.lt_or_eq with hl|he
  · rw [mass,Polynomial.coeff_eq_zero_of_natDegree_lt hl,mul_zero,mul_zero]
    exact T.nonneg hj
  rw [Nat.add_right_comm] at he
  have hq : (Polynomial.backwardDifference (t:ℚ) (T.poly I)).natDegree ≤ n + T.extra :=
    (Polynomial.natDegree_backwardDifference_le _ _).trans (by omega)
  have hh := Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le hq hd' (T.cut_eval I hg)
  have hc := Polynomial.coeff_backwardDifference_natDegree_sub_one (t:ℚ) (T.poly I)
  rw [he,Nat.add_sub_cancel] at hc
  rw [hc,Polynomial.leadingCoeff,he] at hh
  unfold mass
  rw [Nat.add_right_comm n 1,Nat.factorial_succ]
  have h := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℚ) (n+T.extra).factorial)
  push_cast at h ⊢
  linarith only [h]
end Atlas71
end
end

/- AtlasMixedCut71 -/
section
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
open MvPolynomial Koala73.Geometry
variable {σ : Type*} [Finite σ]
local notation "R" => MvPolynomial σ K
variable {U : ι → Submodule K (MvPolynomial σ K)} {I J : Ideal (MvPolynomial σ K)}
variable {D E : Submodule K (MvPolynomial σ K)} {l r : List (Submodule K (MvPolynomial σ K))}
variable {n : ℕ}
variable [Infinite K] {g : MvPolynomial σ K}
theorem gap_moves (hu : Valid U) (he : ∀ D ∈ l, ∃ i, U i = D)
    (hD : Good D) (hi : I ≤ J) (hg : g ∈ J) (hg' : g ∈ D) :
    High (fun d => moves l (col J) (piece U d * D) +
      moves l (col (I.colon {g})) (piece U d) ≤ moves l (col I) (piece U d * D)) := by
  have : ∀ i, Module.Finite K (U i) := fun i => (hu.1 i).2
  have := hD.2
  have := (Good.one (K:=K) (L:=R)).2
  obtain ⟨p,rfl⟩ := list_at he
  have h : ∀ x ∈ (1 : Submodule K R), g*x ∈ D := by
    intro x hx
    obtain ⟨a,rfl⟩ := Submodule.mem_one.mp hx
    rw [mul_comm,← Algebra.smul_def]
    exact D.smul_mem _ hg'
  have ha := gap_up U hi hg h p
  apply ha.mp
  intro d hd
  simp only [steps_sub,moves_steps] at hd
  simp only [sheet,mul_one] at hd
  omega
theorem symbol_split (hl : ProperList l) (hd : dim I ≤ l.length) (g : R) :
    symbol (I ⊔ Ideal.span {g}) l + symbol (I.colon {g}) l ≤ symbol I l := by
  let D := restrictTotalDegree σ K g.totalDegree
  have hg : g ∈ D := by simp [D,mem_restrictTotalDegree]
  have hD : Good D := ⟨by simp [D,mem_restrictTotalDegree],by unfold D; infer_instance⟩
  have hv := canon_valid hl
  have he : ∀ A ∈ l, ∃ i, canon l i = A := fun _ h => canon_mem h
  let J := I ⊔ Ideal.span {g}
  have hj : I ≤ J := le_sup_left
  have h₀ := gap_moves hv he hD hj (Ideal.mem_sup_right (Ideal.mem_span_singleton_self g)) hg
  have h₁ := eval_symbol hv he hd hD
  have h₂ := eval_symbol hv he ((dim_anti hj).trans hd) hD
  have h₃ := symbol_fixed hv he ((dim_anti (Ideal.le_colon : I ≤ I.colon {g})).trans hd)
  obtain ⟨d,ha,hb,hc,he'⟩ := (h₀.both (h₁.both (h₂.both h₃))).use
  rw [hc,he',hb] at ha
  exact ha
theorem symbol_cut (hl : ProperList l) (hd : dim I ≤ l.length+1)
    (hD : Good D) (hp : I.IsPrime) (hn : g ∉ I) (hg : g ∈ D) :
    symbol (I ⊔ Ideal.span {g}) l ≤ symbol I (D::l) := by
  have hv := canon_valid (hl.cons hD)
  have he : ∀ A ∈ D::l, ∃ i, canon (D::l) i = A := fun _ h => canon_mem h
  have hf : ∀ A ∈ l, ∃ i, canon (D::l) i = A := fun A h => he A (by simp [h])
  let J := I ⊔ Ideal.span {g}
  have hj : I ≤ J := le_sup_left
  have h₀ := gap_moves hv hf hD hj (Ideal.mem_sup_right (Ideal.mem_span_singleton_self g)) hg
  have hh : dim J ≤ l.length := (dim_cut hp hn).trans (by omega)
  have h₁ := eval_symbol hv hf hh hD
  have h₂ := symbol_fixed hv he (I:=I) hd
  obtain ⟨d,ha,hb,hc⟩ := (h₀.both (h₁.both h₂)).use
  have hk : I.colon {g} = I := le_antisymm (fun x hx =>
    (hp.mem_or_mem (Submodule.mem_colon_singleton.mp hx : x*g ∈ I)).resolve_right hn) Ideal.le_colon
  rw [hk,hb] at ha
  rw [moves_cons] at hc
  rw [← hc]
  exact le_sub_iff_add_le.mpr ha
end Atlas71.Multi
end
end

/- AtlasJoint71 -/
section
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
open MvPolynomial Koala73.Geometry
variable {σ : Type*} [Finite σ]
local notation "R" => MvPolynomial σ K
variable {U : ι → Submodule K (MvPolynomial σ K)} {I J : Ideal (MvPolynomial σ K)}
variable {D E : Submodule K (MvPolynomial σ K)} {l r : List (Submodule K (MvPolynomial σ K))}
variable {n : ℕ}
variable [Infinite K]
structure Joint (I : Ideal R) (n : ℕ) (S : List (Ideal R)) : Prop where
  has : ∀ J ∈ S, J.IsPrime ∧ I ≤ J ∧ dim J = n
  full : ∀ J : Ideal R, J.IsPrime → I ≤ J → dim J = n → J ∈ S
  global : (S.map (fun J => cost J n)).sum ≤ cost I n
  germs : ∀ T : JetTest σ K, T.mass n I ≤ (S.map (T.mass n)).sum
  budget : ∀ l : List (Submodule K R), ProperList l → l.length = n →
    (S.map (fun J => symbol J l)).sum ≤ symbol I l
theorem weighted_cycle (I : Ideal R) (hn : dim I ≤ n) :
    ∃ S : List (Ideal R), Joint I n S := by
  induction I using WellFounded.induction (wellFounded_gt (α := Ideal R)) with
  | h I ih =>
    by_cases ht : I = ⊤
    · refine ⟨[],?_,?_,?_,?_,?_⟩
      · simp
      · intro J hj hh
        exact (hj.ne_top (top_unique (ht ▸ hh))).elim
      · simpa using cost_nonneg I n hn
      · intro T
        have h : ¬ I ≤ T.center := fun he => T.prime.ne_top (top_unique (ht ▸ he))
        simp [T.away h]
      · intro l hl he
        simpa using symbol_lower hl (I:=I) (by omega)
    rcases hn.lt_or_eq with hl|he
    · refine ⟨[],?_,?_,?_,?_,?_⟩
      · simp
      · intro J hj hh hJ
        exact ((lt_of_le_of_lt (dim_anti hh) hl).ne hJ).elim
      · simp [cost_drop hl]
      · intro T
        simp [T.below hl]
      · intro l hh he
        simp [symbol_drop hh (show dim I < l.length by omega)]
    by_cases hp : I.IsPrime
    · refine ⟨[I],?_,?_,?_,?_,?_⟩
      · simp [hp,he]
      · intro J hj hh hJ
        simp [prime_eq_of_dim hp hj.ne_top hh (by omega)]
      · simp
      · simp
      · simp
    obtain ⟨g,hg,hf⟩ := split_ideal ht hp
    obtain ⟨S,hS⟩ := ih _ hg ((dim_anti hg.le).trans he.le)
    obtain ⟨U,hU⟩ := ih _ hf ((dim_anti hf.le).trans he.le)
    refine ⟨S++U,?_,?_,?_,?_,?_⟩
    · intro J hJ
      rcases List.mem_append.mp hJ with h|h
      · obtain ⟨a,b,c⟩ := hS.has _ h
        exact ⟨a,hg.le.trans b,c⟩
      · obtain ⟨a,b,c⟩ := hU.has _ h
        exact ⟨a,hf.le.trans b,c⟩
    · intro J hj hh hJ
      apply List.mem_append.mpr
      exact (split_prime hh hj g).imp (fun h => hS.full J hj h hJ) (fun h => hU.full J hj h hJ)
    · rw [List.map_append,List.sum_append]
      exact (add_le_add hS.global hU.global).trans (cost_decompose g he.le)
    · intro T
      rw [List.map_append,List.sum_append]
      exact (T.split_mass g he.le).trans (add_le_add (hS.germs T) (hU.germs T))
    · intro l hl hn
      rw [List.map_append,List.sum_append]
      exact (add_le_add (hS.budget l hl hn) (hU.budget l hl hn)).trans
        (symbol_split hl (by omega) g)
def mixed (P : Ideal R) (l : List (Submodule K R)) : ℚ := symbol P l
def deg (P : Ideal R) (D : Submodule K R) : ℚ := mixed P (List.replicate (dim P) D)
theorem mixed_list (S : List (Ideal R)) (l : List (Submodule K R)) :
    (S.map (fun J => mixed J l)).sum = ((S.map (fun J => symbol J l)).sum : ℤ) := by
  induction S with
  | nil => simp
  | cons I S ih => rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih,Int.cast_add]; rfl
structure Divisor (I : Ideal R) (g : R) (n : ℕ) (S : List (Ideal R)) : Prop where
  has : ∀ J ∈ S, J.IsPrime ∧ I ≤ J ∧ g ∈ J ∧ dim J = n
  full : ∀ J : Ideal R, J.IsPrime → I ≤ J → g ∈ J → dim J = n → J ∈ S
  globals : ∀ (l : List (Submodule K R)) (D : Submodule K R), ProperList l → l.length = n →
    Good D → g ∈ D → (S.map (fun J => mixed J l)).sum ≤ mixed I (D::l)
  germs : ∀ (T : JetTest σ K) (t : ℕ), T.order g t →
    t * T.mass (n+1) I ≤ (S.map (T.mass n)).sum
theorem proper_cut {g : MvPolynomial σ K} (hi : I.IsPrime) (hg : g ∉ I) (hd : dim I = n+1) :
    ∃ S, Divisor I g n S := by
  have ht := dim_cut hi hg
  rw [hd,Nat.add_sub_cancel] at ht
  obtain ⟨S,hS⟩ := weighted_cycle _ ht
  refine ⟨S,?_,?_,?_,?_⟩
  · intro J hJ
    obtain ⟨hp,hle,he⟩ := hS.has J hJ
    exact ⟨hp,le_trans le_sup_left hle,hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self g)),he⟩
  · intro J hp hle hmem he
    exact hS.full J hp (sup_le hle (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem))) he
  · intro l D hl hn hD hmem
    rw [mixed_list,mixed]
    exact_mod_cast (hS.budget l hl hn).trans (symbol_cut hl (by omega) hD hi hg hmem)
  · intro T t ho
    exact (T.cut_mass ho hd.le ht).trans (hS.germs T)
end Atlas71.Multi
end
end

/- AtlasPrices71 -/
section
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
open MvPolynomial Koala73.Geometry
variable {σ : Type*} [Finite σ]
local notation "R" => MvPolynomial σ K
variable {U : ι → Submodule K (MvPolynomial σ K)} {I J : Ideal (MvPolynomial σ K)}
variable {D E : Submodule K (MvPolynomial σ K)} {l r : List (Submodule K (MvPolynomial σ K))}
variable {n : ℕ}
omit [Finite σ] in
theorem ProperList.replicate (hD : Good D) (n : ℕ) : ProperList (List.replicate n D) := by
  intro E hE
  exact (List.mem_replicate.mp hE).2.symm ▸ hD
omit [Finite σ] in
theorem ProperList.tail (h : ProperList (D::l)) : ProperList l :=
  fun _ ha => h _ (List.mem_cons_of_mem _ ha)
variable [Infinite K]
theorem mixed_nonneg (hl : ProperList l) (hd : dim I ≤ l.length) : 0 ≤ mixed I l := by
  unfold mixed
  exact_mod_cast symbol_lower hl hd
theorem mixed_drop (hl : ProperList l) (hd : dim I < l.length) : mixed I l = 0 := by
  simp [mixed,symbol_drop hl hd]
theorem mixed_perm (hl : ProperList l) (hd : dim I ≤ l.length) (h : l.Perm r) :
    mixed I l = mixed I r := by rw [mixed,mixed,symbol_perm hl hd h]
theorem mixed_mono (hl : ProperList l) (hd : dim I ≤ l.length+1)
    (hD : Good D) (hE : Good E) (hle : D ≤ E) :
    mixed I (D::l) ≤ mixed I (E::l) := by
  simp only [mixed]
  exact_mod_cast symbol_mono hl hd hD hE hle
theorem mixed_mul (hl : ProperList l) (hd : dim I ≤ l.length+1)
    (hD : Good D) (hE : Good E) :
    mixed I ((D*E)::l) = mixed I (D::l) + mixed I (E::l) := by
  simp only [mixed]
  exact_mod_cast symbol_mul hl hd hD hE
theorem mixed_pow (hl : ProperList l) (hd : dim I ≤ l.length+1)
    (hD : Good D) (b : ℕ) :
    mixed I ((D^b)::l) = (b:ℚ) * mixed I (D::l) := by
  simp only [mixed]
  exact_mod_cast symbol_pow hl hd hD b
theorem deg_nonneg (hD : Good D) (I : Ideal R) : 0 ≤ deg I D :=
  mixed_nonneg (ProperList.replicate hD _) (by simp)
theorem mixed_expand (hl : ProperList l) (hd : dim I ≤ n + l.length)
    (hD : Good D) (b : ℕ) :
    mixed I (List.replicate n (D^b) ++ l) = (b:ℚ)^n * mixed I (List.replicate n D ++ l) := by
  induction n generalizing l with
  | zero => simp
  | succ n ih =>
    have hh : ProperList (List.replicate n (D^b) ++ l) := by
      intro «X» h
      exact (List.mem_append.mp h).elim (ProperList.replicate (hD.pow b) n «X») (hl «X»)
    simp only [List.replicate_succ,List.cons_append]
    rw [mixed_pow hh (by simp only [List.length_append,List.length_replicate];omega) hD]
    rw [mixed_perm (hh.cons hD) (by simp;omega) List.perm_middle.symm,
      ih (hl.cons hD) (by simp;omega),pow_succ',mul_assoc]
    have h' : ProperList (List.replicate n D ++ D::l) := by
      intro «X» hx
      exact (List.mem_append.mp hx).elim (ProperList.replicate hD n «X») ((hl.cons hD) «X»)
    rw [mixed_perm h' (by simp;omega) List.perm_middle]
theorem deg_pow (hD : Good D) (I : Ideal R) (b : ℕ) :
    deg I (D^b) = (b:ℚ)^dim I * deg I D := by
  simpa only [List.append_nil,deg] using mixed_expand (l:=[]) (n:=dim I) (I:=I)
    (by simp [ProperList]) (by simp) hD b
end Atlas71.Multi
end
end
end Twice
