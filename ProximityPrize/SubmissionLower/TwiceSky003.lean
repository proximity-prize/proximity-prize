-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.TwiceSky002
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisDualTime -/
section
namespace Iris71.Dual
structure Phase where
  C : ℕ
  L : ℕ
  L₀ : ℕ
  L₂ : ℕ
  base : ℕ
  s : ℕ
  early : ℕ
  late : ℕ
  axis : ℕ
  loss : ℕ
  proper : ℕ
  curve : ℕ
def first : Phase :=
  ⟨1893245000,51786,11434,268708,16467,226247996,4,6,3508836,1251000000,8400,157⟩
def second : Phase :=
  ⟨1713300000,55705,15353,276546,18429,202000000,5,7,3926726,1350000000,12700,270⟩
def Window.r (W : Window) : ℕ := if W.l ≤ 900000 then 0 else W.l-250000
def Active (z : Entry) (r : ℚ) : Prop :=
  val 900000 < z.t ∧ 0 < r ∧ r ≤ z.t-val 250000
def Phase.eta (P : Phase) (r : ℚ) :=
  if r ≤ val 1100000 then P.early*r
  else if val 1241000 ≤ r then P.late*(r+val 205000) else P.late*r
def Phase.etaN (P : Phase) (r : ℕ) :=
  if r ≤ 1100000 then P.early*r
  else if 1241000 ≤ r then P.late*(r+205000) else P.late*r
def Phase.line (P : Phase) (r d : ℚ) :=
  P.base*r*reciprocal (P.L*d)/d
def Phase.lineN (P : Phase) (r d : ℕ) :=
  «over» (times (P.base*r) (reciprocalN (P.L*d))) d
/-- On the shorter frames the integer defect vanishes. Round the reduced
    upper bound upward before dividing by the available time. -/
def Phase.narrow (P : Phase) := (100*P.C+100)/101
def Phase.cartSize (P : Phase) (r : ℚ) :=
  if val 4000000 ≤ r ∧ P.C ≤ 2000000000 then P.narrow else P.C
def Phase.cart (P : Phase) (r : ℚ) := P.line r (val (P.cartSize r)/r)
def Phase.cartN (P : Phase) (r : ℕ) :=
  P.lineN r (overUp (if 4000000 ≤ r ∧ P.C ≤ 2000000000 then P.narrow else P.C) r)
def Phase.direct (P : Phase) (r d cap : ℚ) :=
  min (P.line r d) (P.base*r/(8*cap))
def Phase.directN (P : Phase) (r d cap : ℕ) :=
  min (P.lineN r d) («over» (P.base*r) (8*cap))
def Phase.payout (P : Phase) (r q : ℚ) := min (P.eta r) (max (P.cart r) q)
def Phase.payoutN (P : Phase) (r q : ℕ) := min (P.etaN r) (max (P.cartN r) q)
def Phase.Paid (P : Phase) (z : Entry) (f : ℚ → ℚ) : Prop :=
  ∀ r, Active z r → P.payout r (f r)*z.N ≤ z.Q
def Phase.Plain (P : Phase) (z : Entry) := P.Paid z (fun _ => 0)
variable {P : Phase} {r d c q : ℕ} {x y : ℚ} {z : Entry} {W : Window}
theorem Window.active (hw : W.Inside z) (hr : 0 < W.r) : Active z (val W.r) := by
  unfold r at hr
  split at hr
  · omega
  rename_i hn
  have h := lt_of_not_ge hn
  refine ⟨lt_of_lt_of_le ?_ hw.left,?_,?_⟩
  · exact lt_of_not_ge fun hh => hn (val_le.mp hh)
  · rw [r,ite_eq_right hn]
    exact val_pos hr
  · rw [r,ite_eq_right hn,val_sub (by omega)]
    linarith only [hw.left]
theorem Phase.etaN_eq (P : Phase) (r : ℕ) : val (P.etaN r) = P.eta (val r) := by
  unfold etaN eta
  simp only [val_le]
  split
  · rw [val_scale]
  split
  · rw [val_scale,val_add]
  rw [val_scale]
theorem Phase.lineN_le (P : Phase) (r : ℕ) (hx : 0 < x) (hd : x ≤ val d) :
    val (P.lineN r d) ≤ P.line (val r) x := by
  unfold lineN line
  have hr : P.L*x ≤ val (P.L*d) := by
    rw [val_scale]
    exact mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)
  have hleft := (over_le (times (P.base*r) (reciprocalN (P.L*d))) d).trans (times_le _ _)
  rw [val_scale] at hleft
  apply (le_div_iff₀ hx).mpr
  exact (mul_le_mul_of_nonneg_left hd (val_nn _)).trans (hleft.trans
    (mul_le_mul_of_nonneg_left (reciprocalN_le hr) (mul_nonneg (Nat.cast_nonneg _) (val_nn _))))
theorem Phase.cartN_le (hP : 0 < P.C) (hr : 0 < r) :
    val (P.cartN r) ≤ P.cart (val r) := by
  unfold cartN cart cartSize
  simp only [val_le]
  refine P.lineN_le r (div_pos (val_pos ?_) (val_pos hr)) (div_over _ hr)
  split
  · unfold narrow
    omega
  · exact hP
theorem Phase.directN_le (P : Phase) (r : ℕ) (hx : 0 < x) (hd : x ≤ val d)
    (hc : 0 < c) : val (P.directN r d c) ≤ P.direct (val r) x (val c) := by
  unfold directN direct
  rw [val_min]
  refine min_le_min (P.lineN_le _ hx hd) ?_
  have hh := over_div (P.base*r) (show 0 < 8*c by omega)
  rw [val_scale,val_scale] at hh
  norm_num at hh
  exact hh
theorem Phase.Paid.localBound_at {f : ℚ → ℚ} (hP : 0 < P.C)
    (h : Active z (val W.r) → P.payout (val W.r) (f (val W.r))*z.N ≤ z.Q)
    (hb : z.Basic) (hw : W.Inside z)
    (hq : Active z (val W.r) → val q ≤ f (val W.r)) :
    val (P.payoutN W.r q) * z.N ≤ z.Q := by
  rcases Nat.eq_zero_or_pos W.r with he|hr
  · simp [payoutN,he,etaN, hb.charge]
  have ha := Window.active hw hr
  apply le_trans _ (h ha)
  apply mul_le_mul_of_nonneg_right _ hb.samples
  unfold payoutN payout
  rw [val_min,val_max,etaN_eq]
  exact min_le_min le_rfl (max_le_max (cartN_le hP hr) (hq ha))
theorem Phase.Paid.localBound {f : ℚ → ℚ} (hP : 0 < P.C) (h : P.Paid z f)
    (hb : z.Basic) (hw : W.Inside z)
    (hq : Active z (val W.r) → val q ≤ f (val W.r)) :
    val (P.payoutN W.r q) * z.N ≤ z.Q :=
  Phase.Paid.localBound_at (f := f) hP (h _) hb hw hq
theorem Phase.Plain.localBound (hP : 0 < P.C) (h : P.Plain z)
    (hb : z.Basic) (hw : W.Inside z) :
    val (P.payoutN W.r 0) * z.N ≤ z.Q :=
  Phase.Paid.localBound hP h hb hw (fun _ => val_zero.le)
end Iris71.Dual
end

/- AtlasRees71 -/
section
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71
open AddMonoidAlgebra
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
abbrev Grade := ℕ × ℕ
abbrev BigRing (L : Type*) [Field L] := AddMonoidAlgebra L Grade
def cell (A B : Submodule K L) (d : Grade) : Submodule K L :=
  A ^ d.1 * B ^ d.2
variable {A B : Submodule K L}
theorem cell_add (A B : Submodule K L) (d e : Grade) :
    cell A B (d+e) = cell A B d * cell A B e := by
  simp only [cell,Prod.fst_add, Prod.snd_add,pow_add]
  ac_rfl
theorem cell_mul {d e : Grade} {x y : L} (hx : x ∈ cell A B d)
    (hy : y ∈ cell A B e) : x*y ∈ cell A B (d+e) := by
  rw [cell_add]
  exact Submodule.mul_mem_mul hx hy
theorem convolution {W U V : Grade → Submodule K L} {f g : BigRing L}
    (hf : ∀ d, f.coeff d ∈ U d) (hg : ∀ d, g.coeff d ∈ V d)
    (hm : ∀ d e x y, x ∈ U d → y ∈ V e → x*y ∈ W (d+e)) (n : Grade) :
    (f*g).coeff n ∈ W n := by
  classical
  rw [coeff_mul]
  simp only [Finsupp.sum]
  apply Submodule.sum_mem
  intro d hd
  apply Submodule.sum_mem
  intro e he
  split
  · next h => rw [← h]; exact hm _ _ _ _ (hf d) (hg e)
  · exact Submodule.zero_mem _
theorem single_system {U : Grade → Submodule K L} {d : Grade} {x : L}
    (hx : x ∈ U d) : ∀ n, (single d x : BigRing L).coeff n ∈ U n := by
  classical
  intro n
  rw [coeff_single, Finsupp.single_apply]
  split
  · next h => rwa [← h]
  · exact Submodule.zero_mem _
def rees (A B : Submodule K L) : Subalgebra K (BigRing L) where
  carrier := {f | ∀ d, f.coeff d ∈ cell A B d}
  add_mem' := fun hf hg d => (cell A B d).add_mem (hf d) (hg d)
  zero_mem' := fun d => (cell A B d).zero_mem
  one_mem' := single_system (d:=0) (x:=1) (by
    simp [cell])
  mul_mem' := fun hf hg => convolution hf hg (fun _ _ _ _ => cell_mul)
  algebraMap_mem' := fun r => single_system (d:=0) (x:=algebraMap K L r) (by
    simp [cell])
theorem monomial_mem {d : Grade} {x : L} (hx : x ∈ cell A B d) :
    single d x ∈ rees A B := single_system hx
theorem coeff_mem (f : rees A B) (d : Grade) : f.val.coeff d ∈ cell A B d :=
  f.property d
theorem single_linear (d : Grade) :
    ∃ f : L →ₗ[K] BigRing L, ∀ x, f x = single d x := by
  refine ⟨{ toFun := single d
            map_add' := single_add d
            map_smul' := ?_ }, fun _ => rfl⟩
  intro r x
  ext t
  simp [Finsupp.single_apply]
theorem generated_power {d : Grade} {R : Subalgebra K (BigRing L)}
    (h : ∀ x ∈ A, single d x ∈ R) (n : ℕ) {y : L} (hy : y ∈ A^n) :
    single (n • d) y ∈ R := by
  refine Submodule.pow_induction_on_left' A
    (C:=fun i x _ => single (i • d) x ∈ R) ?_ ?_ ?_ hy
  · intro r
    rw [zero_smul]
    exact R.algebraMap_mem r
  · intro x y i _ _ hx hy
    rw [single_add]
    exact R.add_mem hx hy
  · intro x hx i y _ hiy
    rw [succ_nsmul, add_comm, ← single_mul_single]
    exact R.mul_mem (h x hx) hiy
theorem generated {R : Subalgebra K (BigRing L)}
    (ha : ∀ x ∈ A, single ((1,0) : Grade) x ∈ R)
    (hb : ∀ x ∈ B, single ((0,1) : Grade) x ∈ R) : rees A B ≤ R := by
  intro f hf
  have h : ∀ d, f.coeff d ∈ cell A B d := hf
  rw [← sum_coeff_single f]
  apply Subalgebra.sum_mem
  intro d _
  rcases d with ⟨i,j⟩
  apply Submodule.mul_induction_on (M:=A^i) (N:=B^j)
      (C:=fun u => single ((i,j) : Grade) u ∈ R) (h (i,j))
  · intro x hx y hy
    have h' := R.mul_mem (generated_power ha i hx) (generated_power hb j hy)
    rw [single_mul_single] at h'
    simpa [Prod.smul_mk] using h'
  · intro x y hx hy
    rw [single_add]
    exact R.add_mem hx hy
theorem generated_span {T : Set L} {d : Grade} {R : Subalgebra K (BigRing L)}
    (ht : ∀ x ∈ T, single d x ∈ R) : ∀ x ∈ Submodule.span K T, single d x ∈ R := by
  obtain ⟨f,hf⟩ := single_linear (K:=K) (L:=L) d
  have h : Submodule.span K T ≤ R.toSubmodule.comap f := by
    apply Submodule.span_le.mpr
    intro x hx
    change f x ∈ R
    rw [hf]
    exact ht _ hx
  intro x hx
  rw [← hf]
  exact h hx
theorem rees_finite (A B : Submodule K L) [Module.Finite K A] [Module.Finite K B] :
    Algebra.FiniteType K (rees A B) := by
  obtain ⟨a,fa,ea⟩ := Submodule.fg_def.mp (Module.Finite.iff_fg.mp (inferInstance : Module.Finite K A))
  obtain ⟨b,fb,eb⟩ := Submodule.fg_def.mp (Module.Finite.iff_fg.mp (inferInstance : Module.Finite K B))
  let T := (single ((1,0) : Grade)) '' a ∪ (single ((0,1) : Grade)) '' b
  have finite : T.Finite := (fa.image _).union (fb.image _)
  have eq : Algebra.adjoin K T = rees A B := by
    apply le_antisymm
    · apply Algebra.adjoin_le
      rintro z (⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩)
      · apply monomial_mem
        have hm : x ∈ A := ea ▸ Submodule.subset_span hx
        simpa [cell] using hm
      · apply monomial_mem
        have hm : x ∈ B := eb ▸ Submodule.subset_span hx
        simpa [cell] using hm
    · apply generated
      · rw [← ea]
        exact generated_span (fun x hx => Algebra.subset_adjoin (Set.mem_union_left _ ⟨x,hx,rfl⟩))
      · rw [← eb]
        exact generated_span (fun x hx => Algebra.subset_adjoin (Set.mem_union_right _ ⟨x,hx,rfl⟩))
  rw [← eq]
  exact Algebra.FiniteType.adjoin_of_finite finite
theorem noetherian_rees (A B : Submodule K L) [Module.Finite K A] [Module.Finite K B] :
    IsNoetherianRing (rees A B) := by
  have := rees_finite A B
  exact Algebra.FiniteType.isNoetherianRing K _
end Atlas71
end
end

/- AtlasColon71 -/
section
set_option maxHeartbeats 1100000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71
open AddMonoidAlgebra
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
def slot (A B : Submodule K L) (n : ℕ) (d : Grade) : Submodule K L where
  carrier := {x | (∀ b ∈ B, x*b ∈ cell A B d) ∧
    (n < d.2 → x ∈ cell A B (d.1,d.2-1))}
  add_mem' := by
    intro x y hx hy
    constructor
    · intro b hb
      rw [add_mul]
      exact Submodule.add_mem _ (hx.1 b hb) (hy.1 b hb)
    · exact fun h => Submodule.add_mem _ (hx.2 h) (hy.2 h)
  zero_mem' := by simp
  smul_mem' := by
    intro r x hx
    constructor
    · intro b hb
      rw [smul_mul_assoc]
      exact Submodule.smul_mem _ r (hx.1 b hb)
    · exact fun h => Submodule.smul_mem _ r (hx.2 h)
theorem cell_succ (A B : Submodule K L) (i j : ℕ) :
    cell A B (i,j+1) = cell A B (i,j) * B := by
  simp only [cell,pow_succ,mul_assoc]
variable {A B : Submodule K L}
theorem slot_mul (n : ℕ) (d e : Grade) (x y : L)
    (hx : x ∈ cell A B d) (hy : y ∈ slot A B n e) :
    x*y ∈ slot A B n (d+e) := by
  constructor
  · intro b hb
    rw [mul_assoc]
    exact cell_mul hx (hy.1 b hb)
  · rcases d with ⟨i,_|j⟩
    · intro h
      have h' : n < e.2 := by simpa using h
      simpa using cell_mul hx (hy.2 h')
    · intro _
      have eq : (((i,j+1) + e : Grade).1, ((i,j+1) + e : Grade).2 - 1) =
          ((i,j):Grade) + e := by ext <;> simp
      rw [eq]
      rw [cell_succ] at hx
      apply Submodule.mul_induction_on (C:=fun u => u*y ∈ cell A B ((i,j)+e)) hx
      · intro a ha b hb
        rw [mul_assoc, mul_comm b]
        exact cell_mul ha (hy.1 b hb)
      · intro a b ha hb
        rw [add_mul]
        exact Submodule.add_mem _ ha hb
def slotIdeal (A B : Submodule K L) (n : ℕ) : Ideal (rees A B) where
  carrier := {f | ∀ d, f.val.coeff d ∈ slot A B n d}
  add_mem' := fun hf hg d => Submodule.add_mem _ (hf d) (hg d)
  zero_mem' := fun _ => Submodule.zero_mem _
  smul_mem' := fun f _ hg => convolution (coeff_mem f) hg (slot_mul n)
def slotChain (A B : Submodule K L) : ℕ →o Ideal (rees A B) where
  toFun := slotIdeal A B
  monotone' := by
    intro n m h f hf d
    exact ⟨(hf d).1,fun k => (hf d).2 (lt_of_le_of_lt h k)⟩
theorem eventual_colon (A B : Submodule K L) [Module.Finite K A] [Module.Finite K B] :
    ∃ n, ∀ i j : ℕ, n < j → ∀ x ∈ cell A B (i,j),
      (∀ b ∈ B, x*b ∈ cell A B (i,j)) → x ∈ cell A B (i,j-1) := by
  have : IsNoetherianRing (rees A B) := noetherian_rees _ _
  obtain ⟨n,hn⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian (rees A B) (rees A B)) (slotChain A B)
  refine ⟨n,?_⟩
  intro i j hj x hx hb
  let f : rees A B := ⟨single ((i,j):Grade) x, monomial_mem hx⟩
  have hs : x ∈ slot A B j (i,j) := ⟨hb,fun h => False.elim (lt_irrefl _ h)⟩
  have hf : f ∈ slotChain A B n := by
    rw [hn j hj.le]
    exact single_system hs
  have h : (single ((i,j):Grade) x : BigRing L).coeff (i,j) ∈ slot A B n (i,j) :=
    hf (i,j)
  rw [coeff_single, Finsupp.single_eq_same] at h
  exact h.2 hj
end Atlas71
end
end

/- AtlasAvoid71 -/
section
set_option maxHeartbeats 380000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71
theorem avoid {K R W M : Type*} [Field K] [Infinite K]
    [CommRing R] [IsNoetherianRing R] [Algebra K R]
    [AddCommGroup W] [Module K W] [AddCommGroup M] [Module R M] [Module.Finite R M]
    (ρ : W →ₗ[K] R) (h : ∀ m : M, (∀ b, ρ b • m = 0) → m = 0)
    {ι : Type*} [Finite ι] (U : ι → Submodule K W) (hu : ∀ i, U i ≠ ⊤) :
    ∃ b : W, (∀ i, b ∉ U i) ∧ ∀ m : M, ρ b • m = 0 → m = 0 := by
  classical
  let T := associatedPrimes R M
  have : Finite T := (associatedPrimes.finite R M).to_subtype
  let bad : T → Submodule K W := fun P => (P.val.restrictScalars K).comap ρ
  have hb : ∀ P, bad P ≠ ⊤ := by
    intro P hp
    obtain ⟨prime,x,hx⟩ := isAssociatedPrime_iff.mp P.property
    have hx0 : x = 0 := by
      apply h
      intro b
      have h1 : ρ b ∈ P.val := show b ∈ bad P by simp [hp]
      simpa [hx,Submodule.mem_colon_singleton] using h1
    exact prime.ne_top (by simp [hx,hx0])
  obtain ⟨b,hb'⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (Sum.elim U bad) (by rintro (i|P); exact hu i; exact hb P)
  refine ⟨b,fun i => hb' (.inl i),?_⟩
  intro m hm
  by_contra hne
  have h1 : ρ b ∈ ⋃ P ∈ associatedPrimes R M, (P : Set R) := by
    rw [biUnion_associatedPrimes_eq_zero_divisors]
    exact ⟨m,hne,hm⟩
  obtain ⟨P,hP,h'⟩ := Set.mem_iUnion₂.mp h1
  exact hb' (.inr ⟨P,hP⟩) h'
theorem avoid_sub {K R W M : Type*} [Field K] [Infinite K]
    [CommRing R] [IsNoetherianRing R] [Algebra K R]
    [AddCommGroup W] [Module K W] [AddCommGroup M] [Module R M] [Module.Finite R M]
    (ρ : W →ₗ[K] R) (S : Submodule R M)
    (h : ∀ m : M, (∀ b, ρ b • m ∈ S) → m ∈ S)
    {ι : Type*} [Finite ι] (U : ι → Submodule K W) (hu : ∀ i, U i ≠ ⊤) :
    ∃ b : W, (∀ i, b ∉ U i) ∧ ∀ m : M, ρ b • m ∈ S → m ∈ S := by
  have ht : ∀ m : M ⧸ S, (∀ b, ρ b • m = 0) → m = 0 := by
    intro m
    obtain ⟨f,rfl⟩ := S.mkQ_surjective m
    simp only [Submodule.mkQ_apply,← Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_eq_zero]
    exact h f
  obtain ⟨b,hb,reg⟩ := avoid ρ ht U hu
  refine ⟨b,hb,?_⟩
  intro m hm
  have h0 := reg (Submodule.Quotient.mk m)
  simpa only [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] using
    h0 (by rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]; exact hm)
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
open AddMonoidAlgebra
def sectionMap (A B : Submodule K L) : B →ₗ[K] rees A B where
  toFun := fun b => ⟨single ((0,1):Grade) b.val, monomial_mem (by simp [cell])⟩
  map_add' := fun b c => Subtype.ext (single_add _ b.val c.val)
  map_smul' := by
    intro k b
    apply Subtype.ext
    obtain ⟨f,hf⟩ := single_linear (K:=K) (L:=L) (0,1)
    change single ((0,1):Grade) (k • b.val) = k • single ((0,1):Grade) b.val
    rw [← hf,← hf,map_smul]
def tailCell (K L : Type*) [Field K] [Field L] [Algebra K L] (n : ℕ) (d : Grade) :
    Submodule K L := if d.2 ≤ n then ⊥ else ⊤
def tailIdeal (A B : Submodule K L) (n : ℕ) : Ideal (rees A B) where
  carrier := {f | ∀ d, f.val.coeff d ∈ tailCell K L n d}
  add_mem' := fun hf hg d => Submodule.add_mem _ (hf d) (hg d)
  zero_mem' := fun _ => Submodule.zero_mem _
  smul_mem' := by
    intro f g hg
    apply convolution (coeff_mem f) hg
    intro d e x y _ hy
    by_cases h : e.2 ≤ n
    · simp [tailCell,h] at hy
      simp [hy]
    · have h' : ¬ d.2+e.2 ≤ n := by omega
      simp [tailCell,h']
def prevCell (A B : Submodule K L) (d : Grade) : Submodule K L :=
  if d.2 = 0 then ⊥ else cell A B (d.1,d.2-1)
def prevIdeal (A B : Submodule K L) : Ideal (rees A B) where
  carrier := {f | ∀ d, f.val.coeff d ∈ prevCell A B d}
  add_mem' := fun hf hg d => Submodule.add_mem _ (hf d) (hg d)
  zero_mem' := fun _ => Submodule.zero_mem _
  smul_mem' := by
    intro f g hg
    apply convolution (coeff_mem f) hg
    intro d e x y hx hy
    rcases e with ⟨i,_|j⟩
    · simp [prevCell] at hy
      simp [hy]
    · simp [prevCell] at hy ⊢
      have ht := cell_mul hx hy
      rw [show d + ((i,j):Grade) = (d.1+i,d.2+j) by rfl] at ht
      exact ht
variable {A B : Submodule K L}
theorem section_at (b : B) (f : rees A B) (d : Grade) :
    (sectionMap A B b * f).val.coeff (((0,1):Grade) + d) = b.val * f.val.coeff d :=
  coeff_single_mul_eq_mul_coeff _ (by simp)
theorem tail_prev (n : ℕ) (hc : ∀ i j : ℕ, n < j → ∀ x ∈ cell A B (i,j),
      (∀ b ∈ B, x*b ∈ cell A B (i,j)) → x ∈ cell A B (i,j-1))
    {f : rees A B} (hf : f ∈ tailIdeal A B n)
    (h : ∀ b, sectionMap A B b * f ∈ prevIdeal A B) : f ∈ prevIdeal A B := by
  rintro ⟨i,j⟩
  by_cases hj : j ≤ n
  · have hz := hf (i,j)
    simp [tailCell,hj] at hz
    simp [hz]
  · have h' : j ≠ 0 := by omega
    simp only [prevCell,h',ite_false]
    apply hc i j (by omega) _ (coeff_mem f (i,j))
    intro b hb
    have H := h ⟨b,hb⟩ (((0,1):Grade)+(i,j))
    rw [section_at, mul_comm] at H
    simpa [prevCell] using H
theorem choose_section [Infinite K] (A B : Submodule K L) [Module.Finite K A] [Module.Finite K B]
    {ι : Type*} [Finite ι] (U : ι → Submodule K B) (hU : ∀ i, U i ≠ ⊤) :
    ∃ b : B, (∀ i, b ∉ U i) ∧ ∃ n : ℕ, ∀ i j, n ≤ j → ∀ x ∈ cell A B (i,j+1),
      b.val * x ∈ cell A B (i,j+1) → x ∈ cell A B (i,j) := by
  have : IsNoetherianRing (rees A B) := noetherian_rees A B
  obtain ⟨n,hc⟩ := eventual_colon A B
  let T : Submodule (rees A B) (rees A B) := tailIdeal A B n
  let S := (prevIdeal A B).submoduleOf T
  have ht : ∀ m : T, (∀ b, sectionMap A B b • m ∈ S) → m ∈ S :=
    fun f => tail_prev n hc f.property
  obtain ⟨b,hb,reg⟩ := avoid_sub (M:=↥T) (sectionMap A B) S ht U hU
  refine ⟨b,hb,n,?_⟩
  intro i j hj x hx hbx
  let d : Grade := (i,j+1)
  let f : rees A B := ⟨single d x, monomial_mem hx⟩
  have hf : f ∈ T := by
    apply single_system (U:=tailCell K L n)
    simp [tailCell,d,show ¬j+1 ≤ n by omega]
  have h0 : sectionMap A B b * f ∈ prevIdeal A B := by
    change ∀ u, (single ((0,1):Grade) b.val * single d x : BigRing L).coeff u ∈ prevCell A B u
    rw [single_mul_single]
    apply single_system
    simpa [prevCell,d] using hbx
  let z : T := ⟨f,hf⟩
  have h1 := reg z h0
  have h2 : (single d x : BigRing L).coeff d ∈ prevCell A B d := h1 d
  rw [coeff_single,Finsupp.single_eq_same] at h2
  simpa [prevCell,d] using h2
end Atlas71
end
end

/- AtlasMulti71 -/
section
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
abbrev G (ι : Type*) := ι → ℕ
abbrev RingM (ι L : Type*) [CommRing L] := AddMonoidAlgebra L (G ι)
def unitAt (i : ι) : G ι := fun j => if j=i then 1 else 0
def piece (V : ι → Submodule K L) (d : G ι) : Submodule K L := ∏ i, V i ^ d i
@[simp] theorem piece_zero (V : ι → Submodule K L) : piece V 0 = 1 := by simp [piece]
@[simp] theorem piece_unit (V : ι → Submodule K L) (i : ι) :
    piece V (unitAt i) = V i := by
  unfold piece
  rw [prod_eq_single i]
  · simp [unitAt]
  · intro j _ hj
    simp [unitAt,hj]
  · simp
theorem unit_sum (d : G ι) : ∑ i, d i • unitAt i = d := by
  funext j
  rw [Finset.sum_apply,sum_eq_single j]
  · simp [unitAt]
  · intro i _ hi
    simp [unitAt,Ne.symm hi]
  · simp
theorem piece_add (V : ι → Submodule K L) (d e : G ι) :
    piece V (d+e) = piece V d * piece V e := by simp [piece,pow_add,prod_mul_distrib]
theorem cell_mul {d e : G ι} {x y : L} (hx : x ∈ piece V d)
    (hy : y ∈ piece V e) : x*y ∈ piece V (d+e) := by
  rw [piece_add]
  exact Submodule.mul_mem_mul hx hy
theorem convolution {W U V : G ι → Submodule K L} {f g : RingM ι L}
    (hf : ∀ d, f.coeff d ∈ U d) (hg : ∀ d, g.coeff d ∈ V d)
    (hm : ∀ d e x y, x ∈ U d → y ∈ V e → x*y ∈ W (d+e)) (n : G ι) :
    (f*g).coeff n ∈ W n := by
  classical
  rw [coeff_mul]
  simp only [Finsupp.sum]
  apply Submodule.sum_mem
  intro d hd
  apply Submodule.sum_mem
  intro e he
  split
  · next h => rw [← h]; exact hm _ _ _ _ (hf d) (hg e)
  · exact Submodule.zero_mem _
theorem single_system {U : G ι → Submodule K L} {d : G ι} {x : L}
    (hx : x ∈ U d) : ∀ n, (single d x : RingM ι L).coeff n ∈ U n := by
  classical
  intro n
  rw [coeff_single, Finsupp.single_apply]
  split
  · next h => rwa [← h]
  · exact Submodule.zero_mem _
def rees (V : ι → Submodule K L) : Subalgebra K (RingM ι L) where
  carrier := {f | ∀ d, f.coeff d ∈ piece V d}
  add_mem' := fun hf hg d => (piece V d).add_mem (hf d) (hg d)
  zero_mem' := fun d => (piece V d).zero_mem
  one_mem' := single_system (d:=0) (x:=1) (by
    rw [piece_zero]; exact Submodule.one_le.mp le_rfl)
  mul_mem' := fun hf hg => convolution hf hg (fun _ _ _ _ => cell_mul)
  algebraMap_mem' := fun r => single_system (d:=0) (x:=algebraMap K L r) (by
    simp)
theorem monomial_mem {d : G ι} {x : L} (hx : x ∈ piece V d) :
    single d x ∈ rees V := single_system hx
theorem coeff_mem (f : rees V) (d : G ι) : f.val.coeff d ∈ piece V d :=
  f.property d
theorem single_linear (d : G ι) :
    ∃ f : L →ₗ[K] RingM ι L, ∀ x, f x = single d x := by
  refine ⟨{ toFun := single d
            map_add' := single_add d
            map_smul' := ?_ }, fun _ => rfl⟩
  intro r x
  ext t
  simp [Finsupp.single_apply]
omit [Fintype ι] in
theorem generated_power {d : G ι} {R : Subalgebra K (RingM ι L)}
    (h : ∀ x ∈ A, single d x ∈ R) (n : ℕ) {y : L} (hy : y ∈ A^n) :
    single (n • d) y ∈ R := by
  refine Submodule.pow_induction_on_left' A
    (C:=fun i x _ => single (i • d) x ∈ R) ?_ ?_ ?_ hy
  · intro r
    rw [zero_smul]
    exact R.algebraMap_mem r
  · intro x y i _ _ hx hy
    rw [single_add]
    exact R.add_mem hx hy
  · intro x hx i y _ hiy
    rw [succ_nsmul, add_comm, ← single_mul_single]
    exact R.mul_mem (h x hx) hiy
theorem generated_span {T : Set L} {d : G ι} {R : Subalgebra K (RingM ι L)}
    (ht : ∀ x ∈ T, single d x ∈ R) : ∀ x ∈ Submodule.span K T, single d x ∈ R := by
  obtain ⟨f,hf⟩ := single_linear (K:=K) (L:=L) d
  have h : Submodule.span K T ≤ R.toSubmodule.comap f := by
    apply Submodule.span_le.mpr
    intro x hx
    change f x ∈ R
    rw [hf]
    exact ht _ hx
  intro x hx
  rw [← hf]
  exact h hx
theorem generated {R : Subalgebra K (RingM ι L)}
    (ha : ∀ i, ∀ x ∈ V i, single (unitAt i) x ∈ R) : rees V ≤ R := by
  intro f hf
  have h : ∀ d, f.coeff d ∈ piece V d := hf
  rw [← sum_coeff_single f]
  apply Subalgebra.sum_mem
  intro d _
  have aux (s : Finset ι) : ∀ x ∈ (∏ i ∈ s, V i ^ d i), single (∑ i ∈ s, d i • unitAt i) x ∈ R := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [prod_empty,sum_empty]
      intro x hx
      obtain ⟨r,hr⟩ := Submodule.mem_one.mp hx
      rw [← hr]
      exact R.algebraMap_mem r
    | @insert i s hi ih =>
      rw [prod_insert hi,sum_insert hi]
      intro x hx
      apply Submodule.mul_induction_on (C:=fun u =>
        single (d i • unitAt i + ∑ j ∈ s, d j • unitAt j) u ∈ R) hx
      · intro a ha' b hb
        rw [← single_mul_single]
        exact R.mul_mem (generated_power (ha i) (d i) ha') (ih _ hb)
      · intro a b ha' hb
        rw [single_add]
        exact R.add_mem ha' hb
  simpa only [unit_sum] using aux univ _ (h d)
theorem rees_finite (V : ι → Submodule K L) [∀ i, Module.Finite K (V i)] :
    Algebra.FiniteType K (rees V) := by
  choose S hS eS using fun i => Submodule.fg_def.mp
    (Module.Finite.iff_fg.mp (inferInstance : Module.Finite K (V i)))
  let T := ⋃ i, (single (unitAt i)) '' S i
  have finite : T.Finite := Set.finite_iUnion fun i => (hS i).image _
  have eq : Algebra.adjoin K T = rees V := by
    apply le_antisymm
    · apply Algebra.adjoin_le
      intro z hz
      obtain ⟨i,x,hx,rfl⟩ := Set.mem_iUnion.mp hz
      apply monomial_mem
      rw [piece_unit,← eS i]
      exact Submodule.subset_span hx
    · apply generated
      intro i
      rw [← eS i]
      exact generated_span (fun x hx => Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨i,x,hx,rfl⟩))
  rw [← eq]
  exact Algebra.FiniteType.adjoin_of_finite finite
theorem noetherian_rees (V : ι → Submodule K L) [∀ i, Module.Finite K (V i)] :
    IsNoetherianRing (rees V) := by
  have := rees_finite V
  exact Algebra.FiniteType.isNoetherianRing K _
end Atlas71.Multi
end
end

/- AtlasSheaf71 -/
section
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
def sheet (V : ι → Submodule K L) (B : Submodule K L) (d : G ι) := piece V d * B
theorem sheet_mul {d e : G ι} {x y : L} (hx : x ∈ piece V d) (hy : y ∈ sheet V B e) :
    x*y ∈ sheet V B (d+e) := by
  rw [sheet,piece_add,mul_assoc]
  exact Submodule.mul_mem_mul hx hy
def moduleM (V : ι → Submodule K L) (B : Submodule K L) : Submodule (rees V) (RingM ι L) where
  carrier := {f | ∀ d, f.coeff d ∈ sheet V B d}
  add_mem' := fun hf hg d => (sheet V B d).add_mem (hf d) (hg d)
  zero_mem' := fun d => (sheet V B d).zero_mem
  smul_mem' := fun f _ h => convolution (coeff_mem f) h (fun _ _ _ _ => sheet_mul)
theorem sheet_mem {d : G ι} {x : L} (h : x ∈ sheet V B d) : single d x ∈ moduleM V B :=
  single_system h
theorem sheet_coeff (f : moduleM V B) (d : G ι) : f.val.coeff d ∈ sheet V B d := f.property d
theorem sheet_span (V : ι → Submodule K L) (B : Submodule K L) :
    moduleM V B = Submodule.span (rees V) (single (0 : G ι) '' (B : Set L)) := by
  let «Z» := Submodule.span (rees V) (single (0 : G ι) '' (B : Set L))
  apply le_antisymm
  · intro f hf
    have h : ∀ d, f.coeff d ∈ sheet V B d := hf
    rw [← sum_coeff_single f]
    apply Submodule.sum_mem
    intro d _
    apply Submodule.mul_induction_on (M:=piece V d) (N:=B)
      (C:=fun u => single d u ∈ «Z») (h d)
    · intro x hx y hy
      have hm := «Z».smul_mem (⟨single d x,monomial_mem hx⟩ : rees V)
        (Submodule.subset_span (show single (0 : G ι) y ∈ single (0 : G ι) '' (B : Set L) from ⟨y,hy,rfl⟩))
      change (single d x : RingM ι L) * single (0 : G ι) y ∈ «Z» at hm
      rwa [single_mul_single,add_zero] at hm
    · intro a b ha hb
      rw [single_add]
      exact «Z».add_mem ha hb
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    apply sheet_mem
    simpa [sheet] using (show x ∈ B from hx)
instance moduleM_finite (V : ι → Submodule K L) (B : Submodule K L) [Module.Finite K B] :
    Module.Finite (rees V) (moduleM V B) := by
  obtain ⟨s,fs,es⟩ := Submodule.fg_def.mp (Module.Finite.iff_fg.mp (inferInstance : Module.Finite K B))
  apply Module.Finite.iff_fg.mpr
  rw [sheet_span]
  let «Z» := Submodule.span (rees V) (single (0 : G ι) '' s)
  have eq : Submodule.span (rees V) (single (0 : G ι) '' (B : Set L)) = «Z» := by
    apply le_antisymm
    · obtain ⟨f,hf⟩ := single_linear (K:=K) (L:=L) (0 : G ι)
      have h : B ≤ («Z».restrictScalars K).comap f := by
        rw [← es]
        apply Submodule.span_le.mpr
        intro x hx
        change f x ∈ «Z»
        rw [hf]
        exact Submodule.subset_span ⟨x,hx,rfl⟩
      apply Submodule.span_le.mpr
      rintro _ ⟨x,hx,rfl⟩
      rw [← hf]
      exact h hx
    · exact Submodule.span_mono (Set.image_mono (by rw [← es];exact Submodule.subset_span))
  rw [eq]
  exact Submodule.fg_span (fs.image _)
theorem finite_piece (V : ι → Submodule K L) [∀ i, Module.Finite K (V i)] (d : G ι) :
    Module.Finite K (piece V d) := by
  suffices ∀ s : Finset ι, Module.Finite K (∏ i ∈ s, V i ^ d i : Submodule K L) from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact Module.Finite.iff_fg.mpr ⟨{1},by simp [Submodule.one_eq_span]⟩
  | @insert i s hi ih =>
    rw [prod_insert hi]
    exact Module.Finite.iff_fg.mpr (((Submodule.FG.of_finite (N:=V i)).pow (d i)).mul Submodule.FG.of_finite)
instance sheet_finite (V : ι → Submodule K L) [∀ i, Module.Finite K (V i)] (B : Submodule K L)
    [Module.Finite K B] (d : G ι) : Module.Finite K (sheet V B d) := by
  have := finite_piece V d
  exact Module.Finite.iff_fg.mpr ((Submodule.FG.of_finite (N:=piece V d)).mul Submodule.FG.of_finite)
end Atlas71.Multi
end
end

/- AtlasRegular71 -/
section
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
variable {d e : G ι} {x y : L} {i : ι}
structure Family (V : ι → Submodule K L) (B : Submodule K L) where
  sub : G ι → Submodule K L
  le : ∀ d, sub d ≤ sheet V B d
  mul : ∀ {d e : G ι} {x y : L}, x ∈ piece V d → y ∈ sub e → x*y ∈ sub (d+e)
variable (S : Family V B)
def Family.lift : Submodule (rees V) (moduleM V B) where
  carrier := {f | ∀ d, f.val.coeff d ∈ S.sub d}
  zero_mem' := fun d => (S.sub d).zero_mem
  add_mem' := fun hf hg d => (S.sub d).add_mem (hf d) (hg d)
  smul_mem' := fun f _ h => convolution (coeff_mem f) h (fun _ _ _ _ => S.mul)
def Family.bar (i : ι) (n : ℕ) (d : G ι) : Submodule K L where
  carrier := {x | (∀ b ∈ V i, x*b ∈ S.sub (d+unitAt i)) ∧ (n < d i → x ∈ S.sub d)}
  add_mem' := fun {x y} hx hy => ⟨fun b hb => by rw [add_mul]; exact (S.sub _).add_mem (hx.1 b hb) (hy.1 b hb),fun h => (S.sub _).add_mem (hx.2 h) (hy.2 h)⟩
  zero_mem' := by simp
  smul_mem' := fun r x hx => ⟨fun b hb => by rw [smul_mul_assoc]; exact (S.sub _).smul_mem _ (hx.1 b hb),fun h => (S.sub _).smul_mem r (hx.2 h)⟩
theorem take_one (h : 0 < d i) : ∃ u : G ι, d = u+unitAt i := by
  refine ⟨d-unitAt i,?_⟩
  funext j
  by_cases hj : j=i
  · simp [unitAt,hj]; omega
  · simp [unitAt,hj]
theorem Family.bar_mul {n : ℕ} (hx : x ∈ piece V d) (hy : y ∈ S.bar i n e) :
    x*y ∈ S.bar i n (d+e) := by
  constructor
  · intro b hb
    rw [mul_assoc,add_assoc]
    exact S.mul hx (hy.1 b hb)
  intro h
  by_cases hd : d i = 0
  · exact S.mul hx (hy.2 (by simpa [hd] using h))
  obtain ⟨u,rfl⟩ := take_one (Nat.pos_of_ne_zero hd)
  rw [piece_add,piece_unit] at hx
  rw [add_right_comm,add_assoc]
  apply Submodule.mul_induction_on (C:=fun x => x*y ∈ S.sub (u+(e+unitAt i))) hx
  · intro a ha b hb
    rw [mul_assoc,mul_comm b]
    exact S.mul ha (hy.1 b hb)
  · intro a b ha hb
    rw [add_mul]
    exact (S.sub _).add_mem ha hb
def Family.barModule (i : ι) (n : ℕ) : Submodule (rees V) (moduleM V B) where
  carrier := {f | ∀ d, f.val.coeff d ∈ S.bar i n d}
  zero_mem' := fun d => (S.bar i n d).zero_mem
  add_mem' := fun hf hg d => (S.bar i n d).add_mem (hf d) (hg d)
  smul_mem' := fun f _ h => convolution (coeff_mem f) h (fun _ _ _ _ => S.bar_mul)
def Family.chain (i : ι) : ℕ →o Submodule (rees V) (moduleM V B) where
  toFun := S.barModule i
  monotone' := by
    intro n m h f hf d
    exact ⟨(hf d).1,fun k => (hf d).2 (lt_of_le_of_lt h k)⟩
theorem Family.saturation [∀ i, Module.Finite K (V i)] [Module.Finite K B] (i : ι) :
    ∃ n, ∀ d : G ι, n < d i → ∀ x ∈ sheet V B d,
      (∀ b ∈ V i, x*b ∈ S.sub (d+unitAt i)) → x ∈ S.sub d := by
  letI := noetherian_rees V
  letI := moduleM_finite V B
  obtain ⟨n,hn⟩ := monotone_stabilizes_iff_noetherian.mpr
    (isNoetherian_of_fg_of_noetherian (moduleM V B) (Submodule.FG.of_finite)) (S.chain i)
  refine ⟨n,?_⟩
  intro d hd x hx hb
  let f : moduleM V B := ⟨single d x,sheet_mem hx⟩
  have hs : x ∈ S.bar i (d i) d := ⟨hb,fun h => False.elim (lt_irrefl _ h)⟩
  have hf : f ∈ S.chain i n := by
    rw [hn _ hd.le]
    exact single_system hs
  have h : (single d x : RingM ι L).coeff d ∈ S.bar i n d := hf d
  rw [coeff_single,Finsupp.single_eq_same] at h
  exact h.2 hd
end Atlas71.Multi
end
end

/- AtlasFilter71 -/
section
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
variable {d e : G ι} {x y : L} {i : ι}
def lin (V : ι → Submodule K L) (i : ι) : V i →ₗ[K] rees V where
  toFun := fun b => ⟨single (unitAt i) b.val, monomial_mem (by simp)⟩
  map_add' := fun b c => Subtype.ext (single_add _ b.val c.val)
  map_smul' := by
    intro r b
    apply Subtype.ext
    obtain ⟨f,hf⟩ := single_linear (K:=K) (L:=L) (unitAt i)
    change single (unitAt i) (r • b.val) = r • single (unitAt i) b.val
    rw [← hf,← hf,map_smul]
def tailSpace (K L : Type*) [Field K] [CommRing L] [Algebra K L] (i : ι)
    (n : ℕ) (d : G ι) : Submodule K L := if d i < n then ⊥ else ⊤
def high (V : ι → Submodule K L) (B : Submodule K L) (i : ι) (n : ℕ) :
    Submodule (rees V) (moduleM V B) where
  carrier := {f | ∀ d, f.val.coeff d ∈ tailSpace K L i n d}
  add_mem' := fun hf hg d => (tailSpace K L i n d).add_mem (hf d) (hg d)
  zero_mem' := fun d => (tailSpace K L i n d).zero_mem
  smul_mem' := by
    intro f g hg
    apply convolution (coeff_mem f) hg
    intro d e x y _ hy
    by_cases h : e i < n
    · simp [tailSpace,h] at hy
      simp [hy]
    · have h' : ¬ d i+e i < n := by omega
      simp [tailSpace,h']
theorem lin_at (i : ι) (b : V i) (f : moduleM V B) (d : G ι) :
    (lin V i b • f).val.coeff (unitAt i + d) = b.val * f.val.coeff d :=
  coeff_single_mul_eq_mul_coeff _ (by simp)
variable (S : Family V B)
theorem avoid_inside {K R W M : Type*} [Field K] [Infinite K]
    [CommRing R] [IsNoetherianRing R] [Algebra K R]
    [AddCommGroup W] [Module K W] [AddCommGroup M] [Module R M] [IsNoetherian R M]
    (ρ : W →ₗ[K] R) (T S : Submodule R M)
    (h : ∀ m ∈ T, (∀ b, ρ b • m ∈ S) → m ∈ S) :
    ∃ b : W, ∀ m ∈ T, ρ b • m ∈ S → m ∈ S := by
  let U := S.submoduleOf T
  have ht : ∀ m : T, (∀ b, ρ b • m ∈ U) → m ∈ U := fun m => h m.val m.property
  obtain ⟨b,_,reg⟩ := avoid_sub (M:=↥T) ρ U ht (fun _ : Empty => ⊥) (by simp)
  exact ⟨b,fun m hm => reg ⟨m,hm⟩⟩
set_option backward.isDefEq.respectTransparency false in
theorem Family.regular [Infinite K] [∀ i, Module.Finite K (V i)] [Module.Finite K B] (i : ι) :
    ∃ b ∈ V i, ∃ n : ℕ, ∀ d : G ι, n ≤ d i → ∀ x ∈ sheet V B d,
      b*x ∈ S.sub (d+unitAt i) → x ∈ S.sub d := by
  have := noetherian_rees V
  have := moduleM_finite V B
  have := isNoetherian_of_fg_of_noetherian (moduleM V B) (Submodule.FG.of_finite)
  obtain ⟨n,hc⟩ := S.saturation i
  let T := high V B i (n+1)
  have ht : ∀ m ∈ T, (∀ b, lin V i b • m ∈ S.lift) → m ∈ S.lift := by
    intro f hf h d
    by_cases hd : d i < n+1
    · have hz : f.val.coeff d ∈ tailSpace K L i (n+1) d := hf d
      simp [tailSpace,hd] at hz
      rw [hz]
      exact Submodule.zero_mem _
    apply hc d (by omega) _ (sheet_coeff f d)
    intro b hb
    have H : (lin V i ⟨b,hb⟩ • f).val.coeff (unitAt i+d) ∈ S.sub (unitAt i+d) :=
      h ⟨b,hb⟩ (unitAt i+d)
    rw [lin_at,mul_comm,add_comm] at H
    exact H
  obtain ⟨b,reg⟩ := avoid_inside (M:=↥(moduleM V B)) (lin V i) T S.lift ht
  refine ⟨b.val,b.property,n+1,?_⟩
  intro d hd x hx hbx
  let f : moduleM V B := ⟨single d x,sheet_mem hx⟩
  have hf : f ∈ T := by
    apply single_system (U:=tailSpace K L i (n+1))
    simp [tailSpace,not_lt_of_ge hd]
  have h0 : lin V i b • f ∈ S.lift := by
    change ∀ u, (single (unitAt i) b.val * single d x : RingM ι L).coeff u ∈ S.sub u
    rw [single_mul_single]
    apply single_system
    rwa [add_comm]
  have h1 := reg f hf h0
  have h2 : (single d x : RingM ι L).coeff d ∈ S.sub d := h1 d
  rwa [coeff_single,Finsupp.single_eq_same] at h2
end Atlas71.Multi
end
end

/- AtlasMRanks71 -/
section
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
variable {d e : G ι} {x y : L} {i : ι}
section
variable {W : Type*} [AddCommGroup W] [Module K W]
theorem image_rank (A : Submodule K L) [Module.Finite K A] (f : L →ₗ[K] W) :
    finrank K (A.map f) + finrank K (A ⊓ LinearMap.ker f : Submodule K L) = finrank K A := by
  have h := (f.domRestrict A).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, (A.equivSubtypeMap _).finrank_eq] at h
  have he : (LinearMap.ker (f.domRestrict A)).map A.subtype = A ⊓ LinearMap.ker f := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.property,hy⟩
    · rintro ⟨h₁,h₂⟩
      exact ⟨⟨x,h₁⟩,h₂,rfl⟩
  rwa [he] at h
theorem add_rank (A B C : Submodule K L) [Module.Finite K A] [Module.Finite K C]
    (f : L →ₗ[K] L) (he : A ⊓ C.comap f = B) :
    (finrank K (C ⊔ A.map f : Submodule K L) : ℤ) =
      finrank K C + finrank K A - finrank K B := by
  let g := C.mkQ.comp f
  have h := image_rank A g
  have hk : A ⊓ LinearMap.ker g = B := by
    rw [← he]
    ext x
    simp [g]
  rw [hk] at h
  have hm : C.map C.mkQ = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨x,hx,rfl⟩
    change Submodule.Quotient.mk x = (0 : L ⧸ C)
    rwa [Submodule.Quotient.mk_eq_zero]
  have hv := image_rank (C ⊔ A.map f) C.mkQ
  rw [Submodule.ker_mkQ,inf_eq_right.mpr le_sup_left,Submodule.map_sup,
    hm,bot_sup_eq] at hv
  unfold g at h
  rw [Submodule.map_comp] at h
  omega
end
end Atlas71.Multi
end
end

/- AtlasMPositive71 -/
section
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
variable {d e : G ι} {x y : L} {i : ι}
theorem sheet_unit (V : ι → Submodule K L) (B : Submodule K L) (i : ι) (d : G ι) :
    sheet V B (d+unitAt i) = sheet V (V i*B) d := by
  rw [sheet,piece_add,piece_unit,mul_assoc,sheet]
theorem sheet_scale {b : L} (hb : b ∈ V i) (hx : x ∈ sheet V B d) :
    b*x ∈ sheet V B (d+unitAt i) := by
  rw [add_comm]
  exact sheet_mul (by rwa [piece_unit]) hx
variable (S : Family V B)
def Family.deriv (i : ι) (b : L) (hb : b ∈ V i) : Family V (V i * B) where
  sub := fun d => S.sub (d+unitAt i) ⊔ (sheet V B d).map (LinearMap.mulLeft K b)
  le := by
    intro d
    rw [← sheet_unit]
    apply sup_le (S.le _)
    rintro _ ⟨x,hx,rfl⟩
    exact sheet_scale hb hx
  mul := by
    intro d e x y hx hy
    obtain ⟨p,hp,q,⟨z,hz,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hy
    rw [mul_add,add_assoc]
    apply Submodule.add_mem_sup (S.mul hx hp)
    exact ⟨x*z,sheet_mul hx hz,by simp only [LinearMap.mulLeft_apply];ac_rfl⟩
def Family.h (d : G ι) := (finrank K (sheet V B d) : ℤ) - finrank K (S.sub d)
def step (i : ι) (f : G ι → ℤ) (d : G ι) := f (d+unitAt i) - f d
def steps : List ι → (G ι → ℤ) → G ι → ℤ
  | [],f => f
  | i::l,f => steps l (step i f)
def High (p : G ι → Prop) := ∃ t : G ι, ∀ d ≥ t, p d
omit [Fintype ι] in
theorem steps_eq {f g : G ι → ℤ} (l : List ι) (h : ∀ d ≥ e, f d = g d) :
    ∀ d ≥ e, steps l f d = steps l g d := by
  induction l generalizing f g with
  | nil => exact h
  | cons i l ih =>
    apply ih
    intro d hd
    rw [step,step,h d hd,h _ (hd.trans (le_add_right (le_refl d)))]
variable [∀ i, Module.Finite K (V i)] [Module.Finite K B]
instance Family.finite (d : G ι) : Module.Finite K (S.sub d) :=
  Submodule.finiteDimensional_of_le (S.le d)
theorem Family.slope (i : ι) (b : L) (hb : b ∈ V i) (d : G ι)
    (h : ∀ x ∈ sheet V B d, b*x ∈ S.sub (d+unitAt i) → x ∈ S.sub d) :
    step i S.h d = (S.deriv i b hb).h d := by
  have he : sheet V B d ⊓ (S.sub (d+unitAt i)).comap (LinearMap.mulLeft K b) = S.sub d := by
    refine le_antisymm (fun _ hx => h _ hx.1 hx.2) ?_
    intro x hx
    refine ⟨S.le d hx,?_⟩
    change b*x ∈ S.sub (d+unitAt i)
    rw [add_comm]
    exact S.mul (by rwa [piece_unit]) hx
  have hr := add_rank _ _ _ _ he
  change (finrank K ((S.deriv i b hb).sub d):ℤ) =
    finrank K (S.sub (d+unitAt i)) + finrank K (sheet V B d) - finrank K (S.sub d) at hr
  simp only [step,Family.h]
  rw [← sheet_unit V B i d,hr]
  omega
theorem Family.increasing [Infinite K] (l : List ι) : High (fun d => 0 ≤ steps l S.h d) := by
  induction l generalizing B with
  | nil =>
    refine ⟨0,fun d _ => ?_⟩
    exact sub_nonneg.mpr (Int.ofNat_le.mpr (Submodule.finrank_mono (S.le d)))
  | cons i l ih =>
    obtain ⟨b,hb,n,hn⟩ := S.regular i
    have : Module.Finite K (V i * B : Submodule K L) := Module.Finite.iff_fg.mpr
      ((Submodule.FG.of_finite (N:=V i)).mul Submodule.FG.of_finite)
    obtain ⟨t,ht⟩ := ih (S.deriv i b hb)
    refine ⟨fun j => t j + n,?_⟩
    intro d hd
    change 0 ≤ steps l (step i S.h) d
    rw [steps_eq (e:=fun j => t j + n) (g:=(S.deriv i b hb).h) l
      (fun u hu => S.slope i b hb u (hn u ((Nat.le_add_left n _).trans (hu i)))) d hd]
    exact ht d (fun j => (Nat.le_add_right _ _).trans (hd j))
end Atlas71.Multi
end
end

/- AtlasHigh71 -/
section
set_option maxHeartbeats 600000
noncomputable section
namespace Atlas71.Multi
open Finset
open scoped Classical
variable {ι : Type*} {f g : G ι → ℤ} {a b m n : ℕ} {d e : G ι} {l : List ι}
def Above (n : ℕ) (d : G ι) := ∀ i, n ≤ d i
def Up (f : G ι → ℤ) := ∀ l, High (fun d => 0 ≤ steps l f d)
def Slow (f : G ι → ℤ) (n : ℕ) := ∃ a b : ℕ, ∀ m ≥ a, f (fun _ => m) ≤ (b:ℤ)*m^n
theorem Above.mono (h : Above n d) (ha : a ≤ n) (he : d ≤ e) : Above a e :=
  fun i => ha.trans ((h i).trans (he i))
theorem Above.add (h : Above n d) (e : G ι) : Above n (d+e) :=
  h.mono le_rfl (fun _ => Nat.le_add_right _ _)
theorem steps_append (l r : List ι) (f : G ι → ℤ) :
    steps (l++r) f = steps r (steps l f) := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih => exact ih (step i f)
theorem Up.partialStep (h : Up f) (i : ι) : Up (step i f) := fun l => h (i::l)
variable [Fintype ι]
theorem High.uniform {P : G ι → Prop} (h : High P) : ∃ n, ∀ d, Above n d → P d := by
  obtain ⟨t,ht⟩ := h
  exact ⟨univ.sup t,fun d hd => ht d fun i => (le_sup (mem_univ i)).trans (hd i)⟩
theorem uniform_all {P : ι → G ι → Prop} (h : ∀ i, High (P i)) :
    ∃ n, ∀ d, Above n d → ∀ i, P i d := by
  choose t ht using fun i => (h i).uniform
  exact ⟨univ.sup t,fun d hd i => ht i d (hd.mono (le_sup (mem_univ i)) le_rfl)⟩
theorem mono_extend (h : ∀ d, Above n d → ∀ i, f d ≤ f (d+unitAt i)) :
    ∀ d, Above n d → ∀ e, d ≤ e → f d ≤ f e := by
  intro d hd e he
  have ha (s : Finset ι) : f d ≤ f (d + ∑ i ∈ s, (e i-d i) • unitAt i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [sum_insert hi,add_comm _ (∑ j ∈ s, _),← add_assoc]
      refine ih.trans ?_
      generalize e i - d i = r
      induction r with
      | zero => simp
      | succ r ihr =>
        rw [succ_nsmul,← add_assoc]
        exact ihr.trans (h _ ((hd.add _).add _) i)
  have eq : d + (e-d) = e := by
    funext i
    exact Nat.add_sub_of_le (he i)
  have hz := ha univ
  rw [show (∑ i, (e i-d i) • unitAt i) = e - d from unit_sum (e-d),eq] at hz
  exact hz
theorem Up.mono (h : Up f) (l : List ι) :
    ∃ n, ∀ d, Above n d → ∀ e, d ≤ e → steps l f d ≤ steps l f e := by
  have h₁ (i : ι) : High (fun d => steps l f d ≤ steps l f (d+unitAt i)) := by
    simpa only [steps_append,show steps [i] (steps l f) = step i (steps l f) from rfl,
      step,sub_nonneg] using h (l++[i])
  obtain ⟨n,hn⟩ := uniform_all h₁
  exact ⟨n,mono_extend hn⟩
theorem push_one {B : ℤ} {i : ι} (hf : ∀ d, Above n d → 0 ≤ f d)
    (hs : ∀ d, Above n d → B ≤ step i f d) (r : ℕ) :
    ∀ e, Above (n+r) e → (r:ℤ)*B ≤ f e := by
  induction r with
  | zero => simpa using hf
  | succ r ih =>
    intro e he
    obtain ⟨u,rfl⟩ := take_one (show 0 < e i by have := he i; omega)
    have hu : Above (n+r) u := by
      intro j
      have hh := he j
      simp only [Pi.add_apply,unitAt] at hh
      split at hh <;> omega
    have h := hs u (hu.mono (by omega) le_rfl)
    rw [step] at h
    push_cast
    linarith only [h,ih u hu]
theorem Up.push (h : Up f) (l : List ι) (hp : High fun d => 1 ≤ steps l f d) :
    ∃ a, ∀ q : ℕ, ∀ e, Above (a + q*l.length) e → (q:ℤ)^l.length ≤ f e := by
  induction l generalizing f with
  | nil =>
    obtain ⟨a,ha⟩ := hp.uniform
    exact ⟨a,by simpa [steps] using ha⟩
  | cons i l ih =>
    obtain ⟨a,ha⟩ := ih (h.partialStep i) hp
    obtain ⟨b,hb⟩ := (h []).uniform
    refine ⟨a+b,?_⟩
    intro q d hd
    rw [List.length_cons,Nat.mul_add,mul_one,← add_assoc] at hd
    rw [List.length_cons,pow_succ']
    exact push_one (n:=a+b+q*l.length) (fun d h => hb d (h.mono (by omega) le_rfl))
      (fun d h => ha q d (h.mono (by omega) le_rfl)) q d hd
theorem Up.zero (h : Up f) (sl : Slow f n) (hl : n < l.length) :
    High (fun d => steps l f d = 0) := by
  obtain ⟨u,hu⟩ := (h l).uniform
  obtain ⟨v,hv⟩ := h.mono l
  refine ⟨fun _ => u+v,?_⟩
  intro d hd
  have hd' : Above (u+v) d := hd
  have hn := hu d (hd'.mono (by omega) le_rfl)
  by_contra hn'
  have hh : High (fun e => 1 ≤ steps l f e) :=
    ⟨d,fun e he => (show 1 ≤ steps l f d by omega).trans
      (hv d (hd'.mono (by omega) le_rfl) e he)⟩
  obtain ⟨a,ha⟩ := h.push l hh
  obtain ⟨r,b,hb⟩ := sl
  let q := a+r+b*(1+l.length)^n+1
  have hq : 0 < q := by unfold q; omega
  have h₁ : a ≤ q := by unfold q; omega
  have h₂ : r ≤ a+q*l.length :=
    (show r ≤ q by unfold q;omega).trans
      ((Nat.le_mul_of_pos_right q (by omega)).trans (Nat.le_add_left _ _))
  have he := (ha q (fun _ => a + q*l.length) (fun _ => le_rfl)).trans (hb _ h₂)
  have he' : q^l.length ≤ b*(a+q*l.length)^n := by exact_mod_cast he
  have h₃ : a+q*l.length ≤ (1+l.length)*q := by rw [add_mul 1 l.length q,one_mul,mul_comm l.length q];omega
  have hu' := he'.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₃ n))
  rw [mul_pow,← mul_assoc] at hu'
  have hs := (Nat.pow_le_pow_right hq hl).trans hu'
  rw [pow_succ'] at hs
  have := Nat.le_of_mul_le_mul_right hs (pow_pos hq n)
  unfold q at this
  omega
theorem Up.constant (h : Up f) (sl : Slow f n) (hl : n ≤ l.length) :
    ∃ c : ℤ, High (fun d => steps l f d = c) := by
  have hz (i : ι) : High (fun d => steps l f (d+unitAt i) = steps l f d) := by
    simpa only [steps_append,show steps [i] (steps l f) = step i (steps l f) from rfl,
      step,sub_eq_zero] using h.zero sl (l:=l++[i]) (by simp;omega)
  obtain ⟨a,ha⟩ := uniform_all hz
  let u : G ι := fun _ => a
  refine ⟨steps l f u,u,?_⟩
  intro d hd
  have h₁ := mono_extend (f:=steps l f) (fun x hx i => (ha x hx i).ge) u (fun _ => le_rfl) d hd
  have h₂ := mono_extend (f:=fun d => -steps l f d)
    (fun x hx i => le_of_eq (by rw [ha x hx i])) u (fun _ => le_rfl) d hd
  omega
end Atlas71.Multi
end
end

/- AtlasGap71 -/
section
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
variable {d e : G ι} {x y : L} {i : ι}
variable (T S : Family V B)
def Family.shift (i : ι) : Family V (V i*B) where
  sub := fun d => T.sub (d+unitAt i)
  le := fun d => (sheet_unit V B i d) ▸ T.le (d+unitAt i)
  mul := by
    intro d e x y hx hy
    rw [add_assoc]
    exact T.mul hx hy
def Family.grow (i : ι) (b : L) (hb : b ∈ V i) : Family V (V i * B) where
  sub := fun d => S.sub (d+unitAt i) ⊔ (T.sub d).map (LinearMap.mulLeft K b)
  le := by
    intro d
    rw [← sheet_unit]
    apply sup_le (S.le _)
    rintro _ ⟨x,hx,rfl⟩
    exact sheet_scale hb (T.le _ hx)
  mul := by
    intro d e x y hx hy
    obtain ⟨p,hp,q,⟨z,hz,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hy
    rw [mul_add,add_assoc]
    apply Submodule.add_mem_sup (S.mul hx hp)
    exact ⟨x*z,T.mul hx hz,by simp only [LinearMap.mulLeft_apply];ac_rfl⟩
theorem Family.grow_le (h : ∀ d, S.sub d ≤ T.sub d)
    (i : ι) (b : L) (hb : b ∈ V i) (d : G ι) :
    (T.grow S i b hb).sub d ≤ (T.shift i).sub d := by
  apply sup_le (h _)
  rintro _ ⟨x,hx,rfl⟩
  change b*x ∈ T.sub (d+unitAt i)
  rw [add_comm]
  exact T.mul (by rwa [piece_unit]) hx
def Family.gap (d : G ι) := (finrank K (T.sub d) : ℤ) - finrank K (S.sub d)
variable [∀ i, Module.Finite K (V i)] [Module.Finite K B]
theorem Family.gap_step (hs : ∀ d, S.sub d ≤ T.sub d) (i : ι) (b : L) (hb : b ∈ V i) (d : G ι)
    (h : ∀ x ∈ sheet V B d, b*x ∈ S.sub (d+unitAt i) → x ∈ S.sub d) :
    step i (T.gap S) d = (T.shift i).gap (T.grow S i b hb) d := by
  have he : T.sub d ⊓ (S.sub (d+unitAt i)).comap (LinearMap.mulLeft K b) = S.sub d := by
    refine le_antisymm (fun _ hx => h _ (T.le _ hx.1) hx.2) ?_
    intro x hx
    refine ⟨hs d hx,?_⟩
    change b*x ∈ S.sub (d+unitAt i)
    rw [add_comm]
    exact S.mul (by rwa [piece_unit]) hx
  have hr := add_rank _ _ _ _ he
  change (finrank K ((T.grow S i b hb).sub d):ℤ) =
    finrank K (S.sub (d+unitAt i)) + finrank K (T.sub d) - finrank K (S.sub d) at hr
  simp only [step,Family.gap]
  rw [hr]
  change _ = (finrank K (T.sub (d+unitAt i)) : ℤ) - _
  omega
theorem Family.gap_up [Infinite K] (hs : ∀ d, S.sub d ≤ T.sub d) : Up (T.gap S) := by
  intro l
  induction l generalizing B with
  | nil =>
    refine ⟨0,fun d _ => ?_⟩
    exact sub_nonneg.mpr (Int.ofNat_le.mpr (Submodule.finrank_mono (hs d)))
  | cons i l ih =>
    obtain ⟨b,hb,n,hn⟩ := S.regular i
    have : Module.Finite K (V i * B : Submodule K L) := Module.Finite.iff_fg.mpr
      ((Submodule.FG.of_finite (N:=V i)).mul Submodule.FG.of_finite)
    obtain ⟨t,ht⟩ := ih _ _ (T.grow_le S hs i b hb)
    refine ⟨fun j => t j + n,?_⟩
    intro d hd
    change 0 ≤ steps l (step i (T.gap S)) d
    rw [steps_eq (e:=fun j => t j + n) (g:=(T.shift i).gap (T.grow S i b hb)) l
      (fun u hu => T.gap_step S hs i b hb u (hn u ((Nat.le_add_left n _).trans (hu i)))) d hd]
    exact ht d (fun j => (Nat.le_add_right _ _).trans (hd j))
end Atlas71.Multi
end
end

/- AtlasMKernel71 -/
section
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
variable {d e : G ι} {x y : L} {i : ι}
variable (V B)
def kernel (I : Ideal L) : Family V B where
  sub := fun d => sheet V B d ⊓ I.restrictScalars K
  le := fun _ => inf_le_left
  mul := fun hx hy => ⟨sheet_mul hx hy.1,Ideal.mul_mem_left _ _ hy.2⟩
def col (I : Ideal L) (B : Submodule K L) : ℤ :=
  finrank K (B.map (Ideal.Quotient.mkₐ K I).toLinearMap)
theorem col_eq (I : Ideal L) (B : Submodule K L) [Module.Finite K B] :
    col I B = (finrank K B : ℤ) - finrank K (B ⊓ I.restrictScalars K : Submodule K L) := by
  have h := image_rank B (Ideal.Quotient.mkₐ K I).toLinearMap
  rw [show LinearMap.ker (Ideal.Quotient.mkₐ K I).toLinearMap = I.restrictScalars K by
    ext; simp [Ideal.Quotient.eq_zero_iff_mem]] at h
  unfold col
  omega
variable {V B}
theorem lift_mul {g : L} (h : ∀ x ∈ A, g*x ∈ B) (hx : x ∈ sheet V A d) :
    g*x ∈ sheet V B d := by
  apply Submodule.mul_induction_on (M:=piece V d) (N:=A)
    (C:=fun x => g*x ∈ sheet V B d) hx
  · intro p hp q hq
    rw [mul_left_comm]
    exact Submodule.mul_mem_mul hp (h _ hq)
  · intro p q hp hq
    rw [mul_add]
    exact Submodule.add_mem _ hp hq
def imageFamily (V : ι → Submodule K L) (I : Ideal L) {g : L} (h : ∀ x ∈ A, g*x ∈ B) :
    Family V B where
  sub := fun d => (kernel V B I).sub d ⊔ (sheet V A d).map (LinearMap.mulLeft K g)
  le := fun d => sup_le ((kernel V B I).le _) (by rintro _ ⟨_,hx,rfl⟩; exact lift_mul h hx)
  mul := by
    intro d e x y hx hy
    obtain ⟨p,hp,q,⟨z,hz,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hy
    rw [mul_add]
    apply Submodule.add_mem_sup ((kernel V B I).mul hx hp)
    exact ⟨x*z,sheet_mul hx hz,by simp only [LinearMap.mulLeft_apply];ac_rfl⟩
variable (V) [∀ i, Module.Finite K (V i)] [Module.Finite K A] [Module.Finite K B]
theorem family_col (I : Ideal L) (B : Submodule K L) [Module.Finite K B] (d : G ι) :
    col I (sheet V B d) = (finrank K (sheet V B d) : ℤ) - finrank K ((kernel V B I).sub d) :=
  col_eq I _
theorem image_rank_eq (I : Ideal L) {g : L} (h : ∀ x ∈ A, g*x ∈ B) (d : G ι) :
    (finrank K ((imageFamily V I h).sub d) : ℤ) =
      finrank K ((kernel V B I).sub d) + col (I.colon {g}) (sheet V A d) := by
  have he : sheet V A d ⊓ ((kernel V B I).sub d).comap (LinearMap.mulLeft K g) =
      (kernel V A (I.colon {g})).sub d := by
    ext x
    constructor
    · rintro ⟨hx,hy⟩
      refine ⟨hx,Submodule.mem_colon_singleton.mpr ?_⟩
      change x*g ∈ I
      rw [mul_comm]
      exact hy.2
    · rintro ⟨hx,hy⟩
      refine ⟨hx,lift_mul h hx,?_⟩
      change g*x ∈ I
      rw [mul_comm]
      exact Submodule.mem_colon_singleton.mp hy
  rw [family_col,← add_sub_assoc]
  exact add_rank _ _ _ _ he
variable [Infinite K]
theorem col_up (I : Ideal L) (B : Submodule K L) [Module.Finite K B] :
    Up (fun d => col I (sheet V B d)) := by
  have h : (fun d => col I (sheet V B d)) = (kernel V B I).h := funext fun _ => family_col _ _ _ _
  rw [h]
  exact (kernel V B I).increasing
theorem gap_up {I J : Ideal L} (hi : I ≤ J) {g : L} (hg : g ∈ J)
    (h : ∀ x ∈ A, g*x ∈ B) :
    Up (fun d => col I (sheet V B d) - col J (sheet V B d) - col (I.colon {g}) (sheet V A d)) := by
  have hs : ∀ d, (imageFamily V I h).sub d ≤ (kernel V B J).sub d := by
    intro d
    apply le_inf ((imageFamily V I h).le _)
    apply sup_le (fun x hx => hi hx.2)
    rintro _ ⟨x,hx,rfl⟩
    exact J.mul_mem_right x hg
  convert (kernel V B J).gap_up (imageFamily V I h) hs using 1
  funext d
  rw [family_col V I,family_col V J,Family.gap,image_rank_eq]
  omega
theorem compare_up (I : Ideal L) (h : A ≤ B) :
    Up (fun d => col I (sheet V B d) - col I (sheet V A d)) := by
  have hp : I.colon ({1} : Set L) = I := by
    ext x
    simp [Submodule.mem_colon_singleton]
  have ht (C : Submodule K L) [Module.Finite K C] : col (⊤ : Ideal L) C = 0 := by
    rw [col_eq,Submodule.restrictScalars_top,inf_top_eq,sub_self]
  have hq := gap_up V (le_top : I ≤ ⊤) (g:=1) (by trivial)
    (A:=A) (B:=B) (fun x hx => by rw [one_mul];exact h hx)
  simpa only [ht,hp,sub_zero] using hq
theorem steps_sub (f g : G ι → ℤ) (l : List ι) (d : G ι) :
    steps l (fun d => f d - g d) d = steps l f d - steps l g d := by
  induction l generalizing f g with
  | nil => rfl
  | cons i l ih =>
    rw [steps,steps,steps,← ih,show step i (fun d => f d - g d) =
      fun d => step i f d - step i g d from funext fun d => by simp only [step];omega]
theorem steps_mono (I : Ideal L) (h : A ≤ B) (l : List ι) :
    High (fun d => steps l (fun x => col I (sheet V A x)) d ≤
      steps l (fun x => col I (sheet V B x)) d) := by
  simpa only [steps_sub,sub_nonneg] using compare_up V I h l
end Atlas71.Multi
end
end
end Twice
