-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.TwiceSky006
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasGeneral71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
variable {W : Type*} [AddCommGroup W] [Module K W]
def General (K : Type*) [Field K] {W : Type*} [AddCommGroup W] [Module K W] (p : W → Prop) :=
  ∃ s : Set (Submodule K W), s.Finite ∧ (∀ t ∈ s, t ≠ ⊤) ∧ ∀ x, (∀ t ∈ s, x ∉ t) → p x
variable {p q : W → Prop}
theorem General.and (hp : General K p) (hq : General K q) : General K (fun x => p x ∧ q x) := by
  obtain ⟨s,hs,hu,h⟩ := hp
  obtain ⟨t,ht,hv,g⟩ := hq
  refine ⟨s∪t,hs.union ht,fun a ha => ha.elim (hu _) (hv _),fun x hx => ?_⟩
  exact ⟨h x (fun t ht => hx t (.inl ht)),g x (fun t ht => hx t (.inr ht))⟩
theorem General.imp (hp : General K p) (h : ∀ x, p x → q x) : General K q := by
  obtain ⟨s,hs,hu,g⟩ := hp
  exact ⟨s,hs,hu,fun x hx => h x (g x hx)⟩
theorem General.choose [Infinite K] (hp : General K p) : ∃ x, p x := by
  obtain ⟨s,hs,hu,g⟩ := hp
  have : Finite s := hs.to_subtype
  obtain ⟨x,hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun a : s => a.val) (fun a => hu _ a.property)
  exact ⟨x,g x (fun t ht => hx ⟨t,ht⟩)⟩
theorem General.avoid (U : Submodule K W) (hu : U ≠ ⊤) :
    General K (fun x => x ∉ U) :=
  ⟨{U},Set.finite_singleton _,by simpa,fun x hx => hx _ rfl⟩
section
variable {R M : Type*} [CommRing R] [IsNoetherianRing R] [Algebra K R]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
theorem general_avoid (ρ : W →ₗ[K] R) (h : ∀ m : M, (∀ b, ρ b • m = 0) → m = 0) :
    General K (fun b => ∀ m : M, ρ b • m = 0 → m = 0) := by
  let T := associatedPrimes R M
  have : Finite T := (associatedPrimes.finite R M).to_subtype
  let bad : T → Submodule K W := fun P => (P.val.restrictScalars K).comap ρ
  refine ⟨Set.range bad,Set.finite_range _,?_,?_⟩
  · rintro _ ⟨P,rfl⟩ hp
    obtain ⟨prime,x,hx⟩ := isAssociatedPrime_iff.mp P.property
    have hx0 : x = 0 := by
      apply h
      intro b
      have h1 : ρ b ∈ P.val := show b ∈ bad P by simp [hp]
      simpa [hx,Submodule.mem_colon_singleton] using h1
    exact prime.ne_top (by simp [hx,hx0])
  · intro b hb m hm
    by_contra hne
    have h1 : ρ b ∈ ⋃ P ∈ associatedPrimes R M, (P : Set R) := by
      rw [biUnion_associatedPrimes_eq_zero_divisors]
      exact ⟨m,hne,hm⟩
    obtain ⟨P,hP,h'⟩ := Set.mem_iUnion₂.mp h1
    exact hb _ ⟨⟨P,hP⟩,rfl⟩ h'
theorem general_sub (ρ : W →ₗ[K] R) (S : Submodule R M)
    (h : ∀ m : M, (∀ b, ρ b • m ∈ S) → m ∈ S) :
    General K (fun b => ∀ m : M, ρ b • m ∈ S → m ∈ S) := by
  have ht : ∀ m : M ⧸ S, (∀ b, ρ b • m = 0) → m = 0 := by
    intro m hm
    obtain ⟨f,rfl⟩ := S.mkQ_surjective m
    simp only [Submodule.mkQ_apply,← Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_eq_zero] at hm ⊢
    exact h f hm
  apply (general_avoid ρ ht).imp
  intro b reg m hm
  have h0 := reg (Submodule.Quotient.mk m)
  simpa only [Submodule.Quotient.mk_eq_zero] using
    h0 (by rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]; exact hm)
theorem general_inside {K R W M : Type*} [Field K]
    [CommRing R] [IsNoetherianRing R] [Algebra K R]
    [AddCommGroup W] [Module K W] [AddCommGroup M] [Module R M] [IsNoetherian R M]
    (ρ : W →ₗ[K] R) (T S : Submodule R M)
    (h : ∀ m ∈ T, (∀ b, ρ b • m ∈ S) → m ∈ S) :
    General K (fun b : W => ∀ m ∈ T, ρ b • m ∈ S → m ∈ S) := by
  let U := S.submoduleOf T
  have ht : ∀ m : T, (∀ b, ρ b • m ∈ U) → m ∈ U := fun m => h m.val m.property
  exact (general_sub ρ U ht).imp (fun _ reg m hm => reg ⟨m,hm⟩)
set_option backward.isDefEq.respectTransparency false in
theorem Family.general (S : Family V B) [∀ i, Module.Finite K (V i)] [Module.Finite K B] (i : ι) :
    General K (fun b : V i => ∃ n : ℕ, ∀ d : G ι, n ≤ d i → ∀ x ∈ sheet V B d,
      b.val*x ∈ S.sub (d+unitAt i) → x ∈ S.sub d) := by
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
  apply (general_inside (M:=↥(moduleM V B)) (lin V i) T S.lift ht).imp
  intro b reg
  refine ⟨n+1,?_⟩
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
end
end Atlas71.Multi
end
end

/- AtlasPencil71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
variable {I J H : Ideal L} {x y b : L} {i j m n : ℕ}
def pencil (A B : Submodule K L) (t : Bool) := if t then B else A
def pair (i j : ℕ) (t : Bool) := if t then j else i
def cell (A B : Submodule K L) (i j : ℕ) := A^i * B^j
instance (A B : Submodule K L) [hA : Module.Finite K A] [hB : Module.Finite K B] (t : Bool) :
    Module.Finite K (pencil A B t) := by cases t; exact hA; exact hB
instance (A B : Submodule K L) [hA : Module.Finite K A] [hB : Module.Finite K B] (i j : ℕ) :
    Module.Finite K (cell A B i j) := by
  exact Module.Finite.iff_fg.mpr (((Module.Finite.iff_fg.mp hA).pow i).mul
    ((Module.Finite.iff_fg.mp hB).pow j))
theorem piece_pair (A B : Submodule K L) (d : G Bool) :
    piece (pencil A B) d = cell A B (d false) (d true) := by
  simp [piece,pencil,cell,mul_comm]
theorem cell_inc (ha : 1 ∈ A) (h : i ≤ n) : cell A B i j ≤ cell A B n j := by
  apply Submodule.mul_le.mpr
  exact fun _ hx _ hy => Submodule.mul_mem_mul (power_inc ha h hx) hy
theorem cell_mul_left (hx : x ∈ A^n) (hy : y ∈ cell A B i j) :
    x*y ∈ cell A B (n+i) j := by
  rw [cell,pow_add,mul_assoc]
  exact Submodule.mul_mem_mul hx hy
theorem cell_mul_right (hx : x ∈ B) (hy : y ∈ cell A B i j) :
    x*y ∈ cell A B i (j+1) := by
  rw [cell,pow_succ,← mul_assoc,mul_comm x]
  exact Submodule.mul_mem_mul hy hx
theorem sheet_pair (A B : Submodule K L) (d : G Bool) :
    sheet (pencil A B) A d = cell A B (d false+1) (d true) := by
  rw [sheet,piece_pair,cell,cell,pow_succ,mul_right_comm]
def hull (B : Submodule K L) := Ideal.span (B : Set L)
theorem hull_prod (A B : Submodule K L) : hull (A*B) = hull A * hull B := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    change A*B ≤ (hull A * hull B).restrictScalars K
    exact Submodule.mul_le.mpr fun _ hx _ hy =>
      Ideal.mul_mem_mul (Ideal.subset_span hx) (Ideal.subset_span hy)
  · rw [hull,hull,Ideal.span_mul_span]
    apply Ideal.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact Ideal.subset_span (Submodule.mul_mem_mul hx hy : x*y ∈ A*B)
theorem hull_pow (B : Submodule K L) (j : ℕ) : hull (B^j) = hull B ^ j := by
  induction j with
  | zero =>
    rw [pow_zero,pow_zero,Ideal.one_eq_top,Ideal.eq_top_iff_one]
    exact Ideal.subset_span (Submodule.one_le.mp (le_refl (1:Submodule K L)))
  | succ j ih => rw [pow_succ,pow_succ,hull_prod,ih]
theorem cell_mem (hx : x ∈ cell A B i j) : x ∈ hull B ^ j := by
  have hs : x ∈ hull (A^i * B^j) := Ideal.subset_span hx
  rw [hull_prod,hull_pow B] at hs
  exact Ideal.mul_le_right hs
theorem Ample.elem (ha : Ample A) (x : L) : ∃ i : ℕ, x ∈ A^i := by
  obtain ⟨i,hi⟩ := ha (Submodule.span K {x}) (Module.Finite.iff_fg.mpr ⟨{x},by simp⟩)
  exact ⟨i,hi (Submodule.subset_span rfl)⟩
theorem cell_all (ha : Ample A) (hu : 1 ∈ A) (hx : x ∈ hull B ^ j) :
    ∃ i : ℕ, x ∈ cell A B i j := by
  rw [← hull_pow] at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact ⟨0,by rw [cell,pow_zero,one_mul];exact hx⟩
  | zero => exact ⟨0,Submodule.zero_mem _⟩
  | add x y _ _ h g =>
    obtain ⟨i,hi⟩ := h
    obtain ⟨k,hk⟩ := g
    exact ⟨max i k,Submodule.add_mem _ (cell_inc hu (le_max_left _ _) hi)
      (cell_inc hu (le_max_right _ _) hk)⟩
  | smul a x _ h =>
    obtain ⟨i,hi⟩ := h
    obtain ⟨k,hk⟩ := ha.elem a
    exact ⟨k+i,cell_mul_left hk hi⟩
end Atlas71.Multi
end
end

/- AtlasSuperficial71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
variable {I J H : Ideal L} {x y b : L} {i j m n : ℕ}
def NZ (I : Ideal L) (b : L) := ∀ x, b*x ∈ I → x ∈ I
theorem NZ.colon (hb : NZ I b) : I.colon {b} = I := by
  refine le_antisymm (fun x hx => hb x ?_) Ideal.le_colon
  rw [mul_comm]
  exact Submodule.mem_colon_singleton.mp hx
theorem NZ.pow (hb : NZ I b) (n : ℕ) : NZ I (b^n) := by
  induction n with
  | zero => intro x hx;simpa using hx
  | succ n ih =>
    intro x hx
    rw [pow_succ',mul_assoc] at hx
    exact ih _ (hb _ hx)
theorem general_NZ [IsNoetherianRing L] (h : ∃ b ∈ B, NZ I b) :
    General K (fun b : B => NZ I b.val) := by
  obtain ⟨x,hx,h⟩ := h
  exact general_sub B.subtype I (fun m hm => h _ (hm ⟨x,hx⟩))
def adic (A B : Submodule K L) (I : Ideal L) : Family (pencil A B) 1 where
  sub := fun d => sheet (pencil A B) 1 d ⊓ (I ⊔ hull B ^ (d true + 1)).restrictScalars K
  le := fun _ => inf_le_left
  mul := by
    intro d e x y hx hy
    refine ⟨sheet_mul hx hy.1,?_⟩
    have hh : y ∈ I ⊔ hull B ^ (e true + 1) := hy.2
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hh
    rw [mul_add]
    apply Submodule.add_mem_sup (Ideal.mul_mem_left I x hu)
    rw [piece_pair] at hx
    rw [Pi.add_apply,add_assoc,pow_add]
    exact Ideal.mul_mem_mul (cell_mem hx) hv
def border (A B : Submodule K L) (I : Ideal L) : Family (pencil A B) A where
  sub := fun d => sheet (pencil A B) A d ⊓ (I.restrictScalars K ⊔ piece (pencil A B) d)
  le := fun _ => inf_le_left
  mul := by
    intro d e x y hx hy
    refine ⟨sheet_mul hx hy.1,?_⟩
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hy.2
    rw [mul_add]
    exact Submodule.add_mem_sup (Ideal.mul_mem_left I x hu) (cell_mul hx hv)
def TailAdic (I H : Ideal L) (b : L) :=
  ∃ n : ℕ, ∀ j ≥ n, ∀ x ∈ H ^ j, b*x ∈ I ⊔ H ^ (j+2) → x ∈ I ⊔ H ^ (j+1)
def TailBorder (A B : Submodule K L) (I : Ideal L) (b : L) :=
  ∃ n : ℕ, ∀ j ≥ n, ∀ i : ℕ, ∀ x ∈ cell A B (i+1) j,
    b*x ∈ I.restrictScalars K ⊔ cell A B i (j+1) → x ∈ I.restrictScalars K ⊔ cell A B i j
theorem pair_succ (i j : ℕ) : pair i j + unitAt true = pair i (j+1) := by
  funext t;cases t <;> simp [pair,unitAt]
variable [Module.Finite K A] [Module.Finite K B]
theorem general_adic (I : Ideal L) (ha : Ample A) (hu : 1 ∈ A) :
    General K (fun b : B => TailAdic I (hull B) b.val) := by
  have := (Good.one (K:=K) (L:=L)).2
  apply ((adic A B I).general true).imp
  rintro b ⟨n,hn⟩
  refine ⟨n,?_⟩
  intro j hj x hx hb
  obtain ⟨i,hi⟩ := cell_all ha hu hx
  have hm : x ∈ sheet (pencil A B) 1 (pair i j) := by
    rw [sheet,mul_one,piece_pair];exact hi
  have hc : b.val*x ∈ (adic A B I).sub (pair i j + unitAt true) := by
    rw [pair_succ]
    constructor
    · rw [sheet,mul_one,piece_pair]
      exact cell_mul_right (A:=A) (B:=B) (i:=i) (j:=j) b.property hi
    · change b.val*x ∈ I ⊔ hull B ^ (j+1+1)
      exact hb
  exact (hn (pair i j) hj x hm hc).2
theorem general_border (I : Ideal L) (A B : Submodule K L)
    [Module.Finite K A] [Module.Finite K B] :
    General K (fun b : B => TailBorder A B I b.val) := by
  apply ((border A B I).general true).imp
  rintro b ⟨n,hn⟩
  refine ⟨n,?_⟩
  intro j hj i x hx hb
  have hm : x ∈ sheet (pencil A B) A (pair i j) := by rw [sheet_pair];exact hx
  have hc : b.val*x ∈ (border A B I).sub (pair i j + unitAt true) := by
    rw [pair_succ]
    constructor
    · rw [sheet_pair]
      exact cell_mul_right (A:=A) (B:=B) (i:=i+1) (j:=j) b.property hx
    · rw [piece_pair]
      exact hb
  have hh := (hn (pair i j) hj x hm hc).2
  rw [piece_pair] at hh
  exact hh
end Atlas71.Multi
end
end

/- AtlasAdic71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
variable {I J H : Ideal L} {x y b : L} {i j m n : ℕ}
theorem NZ.artin [IsNoetherianRing L] (hb : NZ I b) (H : Ideal L) :
    ∃ c : ℕ, ∀ m ≥ c, ∀ x, b*x ∈ I ⊔ H^m → x ∈ I ⊔ H^(m-c) := by
  let J := I ⊔ Ideal.span {b}
  obtain ⟨c,hc⟩ := Ideal.exists_pow_inf_eq_pow_smul H J
  refine ⟨c,?_⟩
  intro m hm x hx
  obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp hx
  have h₁ : v ∈ J := by
    rw [show v = b*x-u by rw [← he,add_sub_cancel_left]]
    exact J.sub_mem (Ideal.mem_sup_right (Ideal.mem_span_singleton'.mpr ⟨x,mul_comm _ _⟩))
      (Ideal.mem_sup_left hu)
  have h₂ : v ∈ H^m ⊓ J := ⟨hv,h₁⟩
  have hc' := hc m hm
  simp only [Ideal.smul_eq_mul,Ideal.mul_top] at hc'
  rw [hc'] at h₂
  have h₃ : v ∈ H^(m-c)*J := by
    apply (Ideal.mul_le (I:=H^(m-c)) (J:=H^c ⊓ J)).mpr
      (fun a ha y hy => Ideal.mul_mem_mul ha hy.2)
    exact h₂
  rw [show J = I ⊔ Ideal.span {b} from rfl,Ideal.mul_sup] at h₃
  obtain ⟨w,hw,t,ht,rfl⟩ := Submodule.mem_sup.mp h₃
  obtain ⟨y,hy,rfl⟩ := Ideal.mem_mul_span_singleton.mp ht
  have h₄ : b*(x-y) ∈ I := by
    rw [mul_sub,← he,← add_assoc,mul_comm y b,add_sub_cancel_right]
    exact I.add_mem hu (Ideal.mul_le_right hw)
  simpa only [sub_add_cancel] using Submodule.add_mem_sup (hb _ h₄) hy
theorem NZ.lift_adic [IsNoetherianRing L] (hb : NZ I b) (h : TailAdic I H b) :
    ∃ n : ℕ, ∀ j ≥ n, ∀ x, b*x ∈ I ⊔ H^(j+1) → x ∈ I ⊔ H^j := by
  obtain ⟨c,hc⟩ := hb.artin H
  obtain ⟨n,hn⟩ := h
  refine ⟨n+c,?_⟩
  intro j hj x hx
  have h₀ := hc (j+1) (by omega) x hx
  suffices ∀ k, n ≤ k → k ≤ j → x ∈ I ⊔ H^k → x ∈ I ⊔ H^j from
    this n le_rfl (by omega) ((sup_le_sup_left (Ideal.pow_le_pow_right (by omega : n ≤ j+1-c)) I) h₀)
  intro k hk hkj
  induction hkj using Nat.decreasingInduction with
  | self => exact id
  | of_succ k hkj ih =>
    intro hh
    apply ih (by omega)
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hh
    have h₁ : b*v ∈ I ⊔ H^(k+2) := by
      rw [mul_add] at hx
      rw [show b*v = (b*u+b*v) - b*u by rw [add_sub_cancel_left]]
      exact Submodule.sub_mem _ ((sup_le_sup_left (Ideal.pow_le_pow_right (by omega : k+2 ≤ j+1)) I) hx)
        (Ideal.mem_sup_left (I.mul_mem_left _ hu))
    exact Submodule.add_mem _ (Ideal.mem_sup_left hu) (hn k hk v hv h₁)
def Filtered (A B : Submodule K L) (I : Ideal L) (b : L) :=
  ∃ n : ℕ, ∀ j ≥ n, ∀ i : ℕ, ∀ x, b*x ∈ I.restrictScalars K ⊔ cell A B i (j+1) →
    x ∈ I.restrictScalars K ⊔ cell A B i j
theorem NZ.filtered [IsNoetherianRing L] (ha : Ample A) (hu : 1 ∈ A)
    (hb : NZ I b) (h : TailAdic I (hull B) b) (ht : TailBorder A B I b) : Filtered A B I b := by
  obtain ⟨n,hn⟩ := hb.lift_adic h
  obtain ⟨r,hr⟩ := ht
  refine ⟨max n r,?_⟩
  intro j hj i x hx
  have h₀ : b*x ∈ I ⊔ hull B ^ (j+1) := by
    obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp hx
    exact Submodule.mem_sup.mpr ⟨u,hu,v,cell_mem hv,he⟩
  obtain ⟨u,hui,v,hv,rfl⟩ := Submodule.mem_sup.mp (hn j (by omega) x h₀)
  obtain ⟨k,hk⟩ := cell_all ha hu hv
  have hh : u+v ∈ I.restrictScalars K ⊔ cell A B (max i k) j :=
    Submodule.add_mem_sup hui (cell_inc hu (le_max_right _ _) hk)
  generalize he : max i k = m at hh
  have hle : i ≤ m := by omega
  clear he hk hv
  induction m,hle using Nat.le_induction with
  | base => exact hh
  | succ k hk ih =>
    apply ih
    obtain ⟨z,hz,w,hw,he⟩ := Submodule.mem_sup.mp hh
    rw [← he] at hx ⊢
    rw [mul_add] at hx
    have ht' : b*w ∈ I.restrictScalars K ⊔ cell A B k (j+1) := by
      rw [show b*w = (b*z+b*w) - b*z by rw [add_sub_cancel_left]]
      exact Submodule.sub_mem _ ((sup_le_sup_left (cell_inc hu hk) (I.restrictScalars K)) hx)
        (Submodule.mem_sup_left (I.mul_mem_left _ hz))
    exact Submodule.add_mem _ (Submodule.mem_sup_left hz) (hr j (by omega) k w hw ht')
theorem general_filtered [IsNoetherianRing L] (ha : Ample A) (hA : Good A)
    [Module.Finite K B] (h : ∃ b ∈ B, NZ I b) :
    General K (fun b : B => NZ I b.val ∧ Filtered A B I b.val) := by
  have := hA.2
  apply ((general_NZ h).and ((general_adic (B:=B) I ha hA.1).and (general_border I A B))).imp
  exact fun _ hh => ⟨hh.1,hh.1.filtered ha hA.1 hh.2.1 hh.2.2⟩
end Atlas71.Multi
end
end

/- AtlasResidualRank71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
variable {I J H : Ideal L} {x y b : L} {i j m n : ℕ}
theorem col_inj [Module.Finite K A] [Module.Finite K B]
    (hb : NZ I b) (h : ∀ x ∈ A, b*x ∈ B) :
    col I A ≤ col I B := by
  let C := B ⊓ I.restrictScalars K
  let f := LinearMap.mulLeft K b
  have he : A ⊓ C.comap f = A ⊓ I.restrictScalars K := by
    ext x
    exact ⟨fun hh => ⟨hh.1,hb x hh.2.2⟩,fun hh => ⟨hh.1,h _ hh.1,I.mul_mem_left _ hh.2⟩⟩
  have h0 := add_rank A _ C f he
  have h1 : C ⊔ A.map f ≤ B := sup_le inf_le_left (by rintro _ ⟨x,hx,rfl⟩;exact h _ hx)
  have h2 := Submodule.finrank_mono h1
  rw [col_eq,col_eq]
  unfold C at *
  omega
theorem col_diff [Module.Finite K A] [Module.Finite K B] (hb : NZ I b)
    (h : ∀ x ∈ A, b*x ∈ B) (hn : ∀ x, b*x ∈ I.restrictScalars K ⊔ B →
      x ∈ I.restrictScalars K ⊔ A) :
    col (I ⊔ Ideal.span {b}) B = col I B - col I A := by
  let C := B ⊓ I.restrictScalars K
  let f := LinearMap.mulLeft K b
  have he : A ⊓ C.comap f = A ⊓ I.restrictScalars K := by
    ext x
    exact ⟨fun hh => ⟨hh.1,hb x hh.2.2⟩,fun hh => ⟨hh.1,h _ hh.1,I.mul_mem_left _ hh.2⟩⟩
  have hq : B ⊓ (I ⊔ Ideal.span {b}).restrictScalars K = C ⊔ A.map f := by
    refine le_antisymm ?_ (sup_le (fun x hx => ⟨hx.1,Ideal.mem_sup_left hx.2⟩) ?_)
    · intro x hx
      have ht : x ∈ I ⊔ Ideal.span {b} := hx.2
      obtain ⟨u,hu,v,hv,eq⟩ := Submodule.mem_sup.mp ht
      obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton'.mp hv
      rw [mul_comm] at eq
      have hy : b*y ∈ I.restrictScalars K ⊔ B :=
        Submodule.mem_sup.mpr ⟨-u,I.neg_mem hu,x,hx.1,by rw [← eq,neg_add_cancel_left]⟩
      obtain ⟨w,hw,z,hz,rfl⟩ := Submodule.mem_sup.mp (hn y hy)
      rw [mul_add,← add_assoc] at eq
      refine Submodule.mem_sup.mpr ⟨u+b*w,⟨?_,I.add_mem hu (I.mul_mem_left _ hw)⟩,b*z,⟨z,hz,rfl⟩,eq⟩
      rw [show u+b*w = x-b*z by rw [← eq,add_sub_cancel_right]]
      exact B.sub_mem hx.1 (h _ hz)
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨h _ hx,Ideal.mem_sup_right (Ideal.mem_span_singleton'.mpr ⟨x,mul_comm x b⟩)⟩
  have h0 := add_rank A _ C f he
  rw [col_eq,hq,h0,col_eq,col_eq]
  unfold C
  omega
def RankStep (A B : Submodule K L) (I J : Ideal L) :=
  ∃ n : ℕ, ∀ j ≥ n, ∀ i, col J (cell A B i (j+1)) =
    col I (cell A B i (j+1)) - col I (cell A B i j)
theorem Filtered.rank [Module.Finite K A] [Module.Finite K B]
    (h : Filtered A B I b) (hb : NZ I b) (hm : b ∈ B) :
    RankStep A B I (I ⊔ Ideal.span {b}) := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n,fun j hj i => col_diff hb (fun _ hx => cell_mul_right hm hx) (hn j hj i)⟩
end Atlas71.Multi
end
end

/- AtlasSaturation71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
variable {I J H : Ideal L} {x y b : L} {i j m n : ℕ}
def satChain (J : Ideal L) (b : L) : ℕ →o Ideal L where
  toFun := fun n => J.colon {b^n}
  monotone' := by
    rintro n m h x hx
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    change x ∈ J.colon {b^(n+k)}
    rw [pow_add]
    apply Submodule.mem_colon_singleton.mpr
    change x*(b^n*b^k) ∈ J
    rw [← mul_assoc]
    exact J.mul_mem_right _ (Submodule.mem_colon_singleton.mp hx : x*b^n ∈ J)
theorem sat_nz [IsNoetherianRing L] (J : Ideal L) (b : L) :
    ∃ n : ℕ, NZ (J.colon {b^n}) b := by
  obtain ⟨n,hn⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian L L) (satChain J b)
  refine ⟨n,?_⟩
  intro x hx
  change x ∈ satChain J b n
  rw [hn (n+1) (by omega)]
  change x ∈ J.colon {b^(n+1)}
  apply Submodule.mem_colon_singleton.mpr
  change x*b^(n+1) ∈ J
  rw [pow_succ',← mul_assoc,mul_comm x]
  exact Submodule.mem_colon_singleton.mp hx
def HighAgree (A B : Submodule K L) (J I : Ideal L) : Prop :=
  ∃ n : ℕ, ∀ j ≥ n, ∀ i, ∀ x ∈ cell A B i j, x ∈ I → x ∈ J
theorem HighAgree.col_eqn (h : HighAgree A B J I) (hj : J ≤ I)
    [Module.Finite K A] [Module.Finite K B] :
    ∃ n : ℕ, ∀ j ≥ n, ∀ i, col I (cell A B i j) = col J (cell A B i j) := by
  obtain ⟨n,hn⟩ := h
  refine ⟨n,?_⟩
  intro j h i
  have he : cell A B i j ⊓ I.restrictScalars K = cell A B i j ⊓ J.restrictScalars K := by
    ext x
    exact ⟨fun hx => ⟨hx.1,hn j h i _ hx.1 hx.2⟩,fun hx => ⟨hx.1,hj hx.2⟩⟩
  rw [col_eq,col_eq,he]
theorem HighAgree.avoid (h : HighAgree A B J I) (ha : Ample A)
    (hJ : J ≤ H) (hp : H.IsPrime) (hb : b ∈ B) (hn : b ∉ H) : I ≤ H := by
  obtain ⟨n,hr⟩ := h
  intro x hx
  obtain ⟨i,hi⟩ := ha.elem x
  have h₀ := hJ (hr n le_rfl i _ (Submodule.mul_mem_mul hi (B.pow_mem_pow hb n))
    (I.mul_mem_right _ hx))
  exact (hp.mem_or_mem h₀).resolve_right (fun h => hn (hp.mem_of_pow_mem n h))
theorem saturation [Infinite K] [IsNoetherianRing L] (J : Ideal L) (A B : Submodule K L)
    [Module.Finite K A] [Module.Finite K B] :
    ∃ b ∈ B, ∃ n : ℕ, NZ (J.colon {b^n}) b ∧ HighAgree A B J (J.colon {b^n}) := by
  have := (Good.one (K:=K) (L:=L)).2
  obtain ⟨b,hb,r,hr⟩ := (kernel (pencil A B) 1 J).regular true
  have hb' : b ∈ B := hb
  obtain ⟨n,hn⟩ := sat_nz J b
  refine ⟨b,hb',n,hn,r,?_⟩
  intro j hj i x hx hh
  have hm : x*b^n ∈ J := Submodule.mem_colon_singleton.mp hh
  clear hh hn
  induction n generalizing x j with
  | zero => simpa using hm
  | succ n ih =>
    have hc : b*x ∈ cell A B i (j+1) := cell_mul_right hb' hx
    have ht := ih (j+1) (by omega : r ≤ j+1) (b*x) hc (by
      rw [pow_succ',← mul_assoc,mul_comm x] at hm
      exact hm)
    have h₁ : x ∈ sheet (pencil A B) 1 (pair i j) := by
      rw [sheet,mul_one,piece_pair];exact hx
    have h₂ : b*x ∈ (kernel (pencil A B) 1 J).sub (pair i j + unitAt true) := by
      rw [pair_succ]
      refine ⟨?_,ht⟩
      rw [sheet,mul_one,piece_pair];exact hc
    exact (hr (pair i j) hj x h₁ h₂).2
end Atlas71.Multi
end
end

/- AtlasRegularCut71 -/
section
set_option maxHeartbeats 1250000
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
theorem NZ.dim_lt (hg : NZ I g) (hi : I ≤ J) (h : g ∈ J) (hp : J ≠ ⊤) : dim J < dim I := by
  let A := standard σ K
  let P := I ⊔ Ideal.span {g}
  have hj : P ≤ J := sup_le hi (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h))
  have hd := dim_anti (show I ≤ P from le_sup_left)
  suffices dim P < dim I from (dim_anti hj).trans_lt this
  by_contra! hh
  have hD : Good A := standard_good σ K
  have hs := symbol_split (ProperList.replicate hD (dim P)) (I:=I) (by simpa using hh) g
  rw [hg.colon] at hs
  have h₀ : symbol P (List.replicate (dim P) A) ≤ 0 := by unfold P at *;omega
  have hu := deg_positive (ne_top_of_le_ne_top hp hj) hD (standard_ample σ K)
  unfold deg mixed at hu
  exact (not_le_of_gt hu) (by exact_mod_cast h₀)
theorem NZ.cut_dim (hg : NZ I g) (hd : dim I ≤ n+1) : dim (I ⊔ Ideal.span {g}) ≤ n := by
  by_cases he : I ⊔ Ideal.span {g} = ⊤
  · rw [he];simp [dim]
  · have h := hg.dim_lt le_sup_left (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)) he
    omega
theorem NZ.symbol_cut (hl : ProperList l) (hd : dim I ≤ l.length+1)
    (hD : Good D) (hn : NZ I g) (hg : g ∈ D) :
    symbol (I ⊔ Ideal.span {g}) l ≤ symbol I (D::l) := by
  have hv := canon_valid (hl.cons hD)
  have he : ∀ A ∈ D::l, ∃ i, canon (D::l) i = A := fun _ h => canon_mem h
  have hf : ∀ A ∈ l, ∃ i, canon (D::l) i = A := fun A h => he A (by simp [h])
  let J := I ⊔ Ideal.span {g}
  have hj : I ≤ J := le_sup_left
  have h₀ := gap_moves hv hf hD hj (Ideal.mem_sup_right (Ideal.mem_span_singleton_self g)) hg
  have hh : dim J ≤ l.length := hn.cut_dim hd
  have h₁ := eval_symbol hv hf hh hD
  have h₂ := symbol_fixed hv he (I:=I) hd
  obtain ⟨d,ha,hb,hc⟩ := (h₀.both (h₁.both h₂)).use
  rw [hn.colon,hb] at ha
  rw [moves_cons] at hc
  rw [← hc]
  exact le_sub_iff_add_le.mpr ha
theorem NZ.mixed_cut (hn : NZ I g) (hl : ProperList l) (hd : dim I ≤ l.length+1)
    (hD : Good D) (hg : g ∈ D) : mixed (I ⊔ Ideal.span {g}) l ≤ mixed I (D::l) := by
  simp only [mixed]
  exact_mod_cast hn.symbol_cut hl hd hD hg
theorem NZ.mass_zero (hn : NZ I g) (T : JetTest σ K) (hg : g ∈ T.center)
    (hi : dim I ≤ n) (ht : n ≤ dim T.center) : T.mass n I = 0 :=
  T.away (fun he => not_le_of_gt (hn.dim_lt he hg T.prime.ne_top) (hi.trans ht))
end Atlas71.Multi
end
end

/- AtlasOrbit71 -/
section
set_option maxHeartbeats 1250000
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
structure OrbitStep (A B : Submodule K R) (I J : Ideal R) (n : ℕ) (S : List (Ideal R)) : Prop where
  dim_le : dim J ≤ n
  free : ∃ z ∈ B, NZ J z
  mono : I ≤ J
  rank : RankStep A B I J
  has : ∀ P ∈ S, P.IsPrime ∧ I ≤ P ∧ hull B ≤ P ∧ dim P = n
  globals : ∀ l : List (Submodule K R), ProperList l → l.length = n →
    ∀ D : Submodule K R, Good D → B ≤ D →
    (S.map (fun P => mixed P l)).sum + mixed J l ≤ mixed I (D::l)
  germs : ∀ (T : JetTest σ K) (t : ℕ), (∀ b ∈ B, T.order b t) →
    t * T.mass (n+1) I ≤ (S.map (T.mass n)).sum + T.mass n J
theorem orbit_step (hD : Good D) (ha : Ample D) [Module.Finite K E]
    (hd : dim I ≤ n+1) (hf : ∃ z ∈ E, NZ I z) :
    ∃ J S, OrbitStep D E I J n S := by
  have := hD.2
  obtain ⟨⟨b,hb⟩,hn,ht⟩ := (general_filtered ha hD hf).choose
  let P := I ⊔ Ideal.span {b}
  have hp : dim P ≤ n := hn.cut_dim hd
  obtain ⟨z,hz,m,hnz,hq⟩ := saturation P D E
  let J := P.colon {z^m}
  have hpj : P ≤ J := Ideal.le_colon
  have hj := (dim_anti hpj).trans hp
  let Q := P ⊔ Ideal.span {z^m}
  have hpq : P ≤ Q := le_sup_left
  obtain ⟨S,hS⟩ := weighted_cycle Q ((dim_anti hpq).trans hp)
  refine ⟨J,S,hj,⟨z,hz,hnz⟩,le_trans le_sup_left hpj,?_,?_,?_,?_⟩
  · obtain ⟨u,hu⟩ := ht.rank hn hb
    obtain ⟨v,hv⟩ := hq.col_eqn hpj
    refine ⟨u+v,fun j h i => ?_⟩
    rw [hv (j+1) (by omega),hu j (by omega)]
  · intro L hL
    obtain ⟨prime,hle,he⟩ := hS.has L hL
    have hl := hpq.trans hle
    refine ⟨prime,le_trans le_sup_left hl,Ideal.span_le.mpr ?_,he⟩
    intro x hx
    by_contra h
    have h₁ := hq.avoid ha hl prime hx h
    have h₂ : z^m ∈ L := hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    have h₃ := (hnz.pow m).dim_lt h₁ h₂ prime.ne_top
    exact (not_lt.mpr (hj.trans he.ge)) h₃
  · intro l hl he A hA hle
    rw [mixed_list,mixed,mixed,← Int.cast_add]
    apply Int.cast_le.mpr
    exact (add_le_add_left (hS.budget l hl he) _).trans
      ((symbol_split hl (I:=P) (by omega) (z^m)).trans
        (hn.symbol_cut hl (by omega) hA (hle hb)))
  · intro T t ho
    exact (T.cut_mass (ho b hb) hd hp).trans
      ((T.split_mass (z^m) hp).trans (add_le_add_left (hS.germs T) _))
theorem OrbitStep.end_germ {S : List (Ideal R)} (h : OrbitStep D E I J n S)
    (T : JetTest σ K) (he : hull E ≤ T.center) (ht : n ≤ dim T.center) :
    T.mass n J = 0 := by
  obtain ⟨b,hb,hn⟩ := h.free
  exact hn.mass_zero T (he (Ideal.subset_span hb)) h.dim_le ht
end Atlas71.Multi
end
end

/- AtlasMotion71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
variable {I J H : Ideal L} {x y b : L} {i j m n : ℕ}
def ranks (A B : Submodule K L) (I : Ideal L) : Table := fun i j => col I (cell A B i j)
def Motion (A B : Submodule K L) (I : Ideal L) (n : ℕ) (d : ℕ → ℕ) : Prop :=
  ∀ u v : ℕ, u+v=n → ∃ k : ℕ, ∀ i j, k ≤ i → k ≤ j → delta u v (ranks A B I) i j = d v
variable {d : ℕ → ℕ}
theorem Motion.step (h : Motion A B I (n+1) d) (s : RankStep A B I J) :
    Motion A B J n (fun i => d (i+1)) := by
  intro u v he
  obtain ⟨k,hk⟩ := h u (v+1) (by omega)
  obtain ⟨r,hr⟩ := s
  have hm : ∀ i j, 0 ≤ i → r ≤ j → Atlas71.col (ranks A B I) i j = ranks A B J (i+0) (j+1) :=
    fun i j _ h => (hr j h i).symm
  refine ⟨k+r+1,?_⟩
  intro i j hi hj
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ j by omega)
  rw [Nat.add_comm 1 t]
  exact (delta_shift hm u v i t (Nat.zero_le _) (by omega)).symm.trans (hk i t (by omega) (by omega))
theorem Coeff_shift {f : ℕ → ℤ} {c : ℤ} (h : Coeff f n c) (a : ℕ) :
    Coeff (fun m => f (m+a)) n c := by
  obtain ⟨k,hk⟩ := h
  have hh (r m : ℕ) : diff^[r] (fun m => f (m+a)) m = diff^[r] f (m+a) := by
    induction r generalizing m with
    | zero => rfl
    | succ r ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',diff,diff,
        ih,ih,show m+1+a=m+a+1 by omega]
  exact ⟨k,fun m hm => (hh n m).trans (hk _ (by omega))⟩
theorem Motion.pure (h : Motion A B I n d) :
    ∃ j : ℕ, Coeff (fun m => col I (cell A B m j)) n (d 0) := by
  obtain ⟨k,hk⟩ := h n 0 rfl
  have hh (r m : ℕ) : diff^[r] (fun m => col I (cell A B m k)) m =
      delta r 0 (ranks A B I) m k := by
    induction r generalizing m with
    | zero => rfl
    | succ r ih =>
      rw [Function.iterate_succ_apply',diff,delta_succ,row,ih,ih]
  exact ⟨k,k,fun m hm => (hh n m).trans (hk _ _ hm le_rfl)⟩
theorem Motion.coefficient (h : Motion A B I n d)
    (hA : Good A) (ha : Ample A) [Module.Finite K B] (hf : ∃ z ∈ B, NZ I z)
    {r : ℤ} (hc : Coeff (fun m => col I (A^m)) n r) : r = d 0 := by
  obtain ⟨j,hj⟩ := h.pure
  obtain ⟨z,hz,hn⟩ := hf
  have := hA.2
  refine le_antisymm (hc.compare hj ⟨0,?_⟩) ?_
  · intro m _
    have := (hA.pow m).2
    exact col_inj (hn.pow j) (fun x hx => by rw [mul_comm]; exact Submodule.mul_mem_mul hx (B.pow_mem_pow hz j))
  · obtain ⟨a,ha'⟩ := ha (B^j) (Module.Finite.iff_fg.mpr ((Submodule.FG.of_finite (N:=B)).pow _))
    refine hj.compare (Coeff_shift hc a) ⟨0,?_⟩
    intro m _
    have := (hA.pow (m+a)).2
    have ht : cell A B m j ≤ A^(m+a) := by
      rw [pow_add]
      exact Submodule.mul_le.mpr fun _ hx _ hy => Submodule.mul_mem_mul hx (ha' hy)
    unfold col
    exact_mod_cast Submodule.finrank_mono
      (Submodule.map_mono (f:=(Ideal.Quotient.mkₐ K I).toLinearMap) ht)
open MvPolynomial Koala73.Geometry
variable {σ : Type*} [Finite σ]
local notation "R" => MvPolynomial σ K
variable {U : ι → Submodule K (MvPolynomial σ K)} {I J : Ideal (MvPolynomial σ K)}
variable {D E : Submodule K (MvPolynomial σ K)} {l r : List (Submodule K (MvPolynomial σ K))}
variable {n : ℕ}
variable [Infinite K] {g : MvPolynomial σ K}
theorem Motion.identity (h : Motion D E I n d)
    (hD : Good D) (ha : Ample D) [Module.Finite K E] (hf : ∃ z ∈ E, NZ I z)
    (hd : dim I ≤ n) (hp : 0 < d 0) : dim I = n ∧ deg I D = d 0 := by
  have hc := pure_symbol I hD ha hd
  have he := h.coefficient hD ha hf hc
  rw [he] at hc
  have hi : I ≠ ⊤ := by
    rintro rfl
    have he' : Coeff (fun m => col (⊤ : Ideal R) (D^m)) n 0 := by
      have h0 (m : ℕ) : col (⊤ : Ideal R) (D^m) = 0 := by
        have := (hD.pow m).2
        rw [col_eq,Submodule.restrictScalars_top,inf_top_eq,sub_self]
      have hh (r m : ℕ) : diff^[r] (fun m => col (⊤ : Ideal R) (D^m)) m = 0 := by
        induction r generalizing m with
        | zero => exact h0 m
        | succ r ih => rw [Function.iterate_succ_apply',diff,ih,ih,sub_self]
      exact ⟨0,fun m _ => hh n m⟩
    have := hc.unique he'
    omega
  exact pure_identify hi hD ha hp hc
end Atlas71.Multi
end
end

/- AtlasInitial71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Module MvPolynomial Koala73.Geometry
open scoped Classical
universe uK
variable {σ K L : Type uK} [Field K] [Field L] [Algebra K L]
local notation "R" => MvPolynomial σ K
variable {A B : Submodule K (MvPolynomial σ K)} {φ : MvPolynomial σ K →ₐ[K] L} {c : L} {n : ℕ}
theorem scaled_prod (A B : Submodule K R) (φ : R →ₐ[K] L) (a b : L) :
    scaled φ A a * scaled φ B b = scaled φ (A*B) (a*b) := by
  apply le_antisymm
  · apply Submodule.mul_le.mpr
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩ _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
    change a*φ x*(b*φ y) ∈ _
    rw [mul_mul_mul_comm,← map_mul]
    exact scaled_mem (Submodule.mul_mem_mul hx hy) _
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    apply Submodule.mul_induction_on (C:=fun x => a*b*φ x ∈ scaled φ A a * scaled φ B b) hx
    · intro x hx y hy
      change a*b*φ (x*y) ∈ _
      rw [map_mul,mul_mul_mul_comm]
      exact Submodule.mul_mem_mul (scaled_mem hx _) (scaled_mem hy _)
    · intro x y hx hy
      rw [map_add,mul_add]; exact Submodule.add_mem _ hx hy
theorem scaled_zero (φ : R →ₐ[K] L) : scaled φ 1 1 = 1 := by
  refine le_antisymm ?_ (Submodule.one_le.mpr ?_)
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    obtain ⟨a,rfl⟩ := Submodule.mem_one.mp hx
    change 1*φ (algebraMap K R a) ∈ _
    rw [one_mul,AlgHom.commutes]
    exact Submodule.mem_one.mpr ⟨_,rfl⟩
  · simpa only [map_one,one_mul] using
      (scaled_mem (φ:=φ) (Submodule.one_le.mp (le_refl (1:Submodule K R))) 1)
theorem scaled_pow (φ : R →ₐ[K] L) (A : Submodule K R) (c : L) (m : ℕ) :
    (scaled φ A c)^m = scaled φ (A^m) (c^m) := by
  induction m with
  | zero => simp only [pow_zero,scaled_zero]
  | succ m ih => rw [pow_succ,ih,scaled_prod,pow_succ,pow_succ]
theorem scaled_plain (φ : R →ₐ[K] L) (A : Submodule K R) :
    scaled φ A 1 = A.map φ.toLinearMap := by simp [scaled]
theorem scaled_table (hm : RationalModel φ) (hc : c ≠ 0)
    (A B : Submodule K R) [Module.Finite K A] [Module.Finite K B] :
    H (A.map φ.toLinearMap) (scaled φ B c) = ranks A B ⊥ := by
  funext i j
  have he : Atlas71.cell (A.map φ.toLinearMap) (scaled φ B c) (i,j) =
      scaled φ (cell A B i j) (c^j) := by
    change (A.map φ.toLinearMap)^i * (scaled φ B c)^j = _
    rw [← scaled_plain,scaled_pow,scaled_pow,scaled_prod,one_pow,one_mul,cell]
  rw [H,Hilb,he,scaled_rank hm.injective _ (pow_ne_zero _ hc),ranks,col_eq,
    Submodule.restrictScalars_bot,inf_bot_eq]
  simp
theorem scaled_motion (hm : RationalModel φ) (hc : c ≠ 0)
    [Module.Finite K A] [Module.Finite K B]
    (p : Atlas71.Profile (A.map φ.toLinearMap) (scaled φ B c) n) : Motion A B ⊥ n p.d := by
  intro u v h
  obtain ⟨k,hk⟩ := p.degree u v h
  rw [scaled_table hm hc A B] at hk
  exact ⟨k,fun i j hi hj => hk i j (by omega) (fun _ => hi) (fun _ => hj)⟩
end Atlas71.Multi
end
end

/- AtlasPowerCol71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
variable {I J H : Ideal L} {x y b : L} {i j m n : ℕ}
theorem col_div [Module.Finite K A] [Module.Finite K B]
    (h : ∀ x ∈ A, b*x ∈ B) (hn : ∀ x, b*x ∈ I.restrictScalars K ⊔ B →
      x ∈ (I.colon {b}).restrictScalars K ⊔ A) :
    col (I ⊔ Ideal.span {b}) B = col I B - col (I.colon {b}) A := by
  let C := B ⊓ I.restrictScalars K
  let f := LinearMap.mulLeft K b
  have hiff (x : L) : b*x ∈ I ↔ x ∈ I.colon {b} := by
    rw [mul_comm,Submodule.mem_colon_singleton];rfl
  have he : A ⊓ C.comap f = A ⊓ (I.colon {b}).restrictScalars K := by
    ext x
    exact ⟨fun hh => ⟨hh.1,(hiff x).mp hh.2.2⟩,fun hh => ⟨hh.1,h _ hh.1,(hiff x).mpr hh.2⟩⟩
  have hq : B ⊓ (I ⊔ Ideal.span {b}).restrictScalars K = C ⊔ A.map f := by
    refine le_antisymm ?_ (sup_le (fun x hx => ⟨hx.1,Ideal.mem_sup_left hx.2⟩) ?_)
    · intro x hx
      have ht : x ∈ I ⊔ Ideal.span {b} := hx.2
      obtain ⟨u,hu,v,hv,eq⟩ := Submodule.mem_sup.mp ht
      obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton'.mp hv
      rw [mul_comm] at eq
      have hy : b*y ∈ I.restrictScalars K ⊔ B :=
        Submodule.mem_sup.mpr ⟨-u,I.neg_mem hu,x,hx.1,by rw [← eq,neg_add_cancel_left]⟩
      obtain ⟨w,hw,z,hz,rfl⟩ := Submodule.mem_sup.mp (hn y hy)
      rw [mul_add,← add_assoc] at eq
      refine Submodule.mem_sup.mpr ⟨u+b*w,⟨?_,I.add_mem hu ((hiff w).mpr hw)⟩,b*z,⟨z,hz,rfl⟩,eq⟩
      rw [show u+b*w = x-b*z by rw [← eq,add_sub_cancel_right]]
      exact B.sub_mem hx.1 (h _ hz)
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨h _ hx,Ideal.mem_sup_right (Ideal.mem_span_singleton'.mpr ⟨x,mul_comm x b⟩)⟩
  have h0 := add_rank A _ C f he
  rw [col_eq,hq,h0,col_eq,col_eq]
  unfold C
  omega
theorem col_mono [Module.Finite K B] (I : Ideal L) (h : A ≤ B) :
    col I A ≤ col I B := by
  unfold col
  exact_mod_cast Submodule.finrank_mono
    (Submodule.map_mono (f:=(Ideal.Quotient.mkₐ K I).toLinearMap) h)
theorem col_le [Module.Finite K A] (h : I ≤ J) : col J A ≤ col I A := by
  rw [col_eq,col_eq]
  have hp : A ⊓ I.restrictScalars K ≤ A ⊓ J.restrictScalars K :=
    inf_le_inf_left _ (fun _ hx => h hx)
  have := Submodule.finrank_mono hp
  omega
theorem col_power [Module.Finite K A] (b : L) (h : ∀ x, b*x ∈ A → x ∈ A) (r : ℕ) :
    col (Ideal.span {b^r}) A ≤ (r:ℤ) * col (Ideal.span {b}) A := by
  induction r with
  | zero =>
    rw [pow_zero,Ideal.span_singleton_one,col_eq,Submodule.restrictScalars_top,inf_top_eq]
    simp
  | succ r ih =>
    let I := Ideal.span {b^(r+1)}
    let D := A.comap (LinearMap.mulLeft K b)
    have hd : D ≤ A := fun x hx => h x hx
    have : Module.Finite K D := Submodule.finiteDimensional_of_le hd
    have hl : Ideal.span {b^r} ≤ I.colon {b} := by
      apply Ideal.span_le.mpr
      apply Set.singleton_subset_iff.mpr
      apply Submodule.mem_colon_singleton.mpr
      change b^r*b ∈ I
      rw [← pow_succ]
      exact Ideal.mem_span_singleton_self _
    have hi : I ≤ Ideal.span {b} := by
      apply Ideal.span_le.mpr
      exact Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton'.mpr ⟨b^r,(pow_succ _ _).symm⟩)
    have hn : ∀ x, b*x ∈ I.restrictScalars K ⊔ A → x ∈ (I.colon {b}).restrictScalars K ⊔ D := by
      intro x hx
      obtain ⟨u,hu,v,hv,eq⟩ := Submodule.mem_sup.mp hx
      obtain ⟨y,hy⟩ := Ideal.mem_span_singleton'.mp (hi hu)
      refine Submodule.mem_sup.mpr ⟨y,Submodule.mem_colon_singleton.mpr (hy.symm ▸ hu : y*b ∈ I),
        x-y,?_,add_sub_cancel _ _⟩
      change b*(x-y) ∈ A
      rw [mul_sub,mul_comm b y,hy,← eq,add_sub_cancel_left]
      exact hv
    have he := col_div (b:=b) (I:=I) (B:=A) (A:=D) (fun _ hx => hx) hn
    rw [sup_eq_right.mpr hi] at he
    have hh := ((col_mono (I.colon {b}) hd).trans (col_le hl)).trans ih
    rw [Nat.cast_succ,add_mul,one_mul]
    change col I A ≤ _
    omega
end Atlas71.Multi
end
end

/- AtlasTower71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
variable {I J H : Ideal L} {x y b : L} {i j m n : ℕ}
theorem Ample.inc (ha : Ample A) (h : A ≤ B) : Ample B := by
  intro D hd
  obtain ⟨n,hn⟩ := ha D hd
  refine ⟨n,hn.trans ?_⟩
  clear hn
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact Submodule.mul_le.mpr fun _ hx _ hy => Submodule.mul_mem_mul (ih hx) (h hy)
theorem le_prod (hB : 1 ∈ B) : A ≤ A*B := fun _ hx => by
  simpa only [mul_one] using Submodule.mul_mem_mul hx hB
theorem pencil_good (ha : Ample A) (hA : Good A) (hB : Good B) : Valid (pencil A B) := by
  refine ⟨?_,ha.inc ?_⟩
  · intro t;cases t; exact hA;exact hB
  · rw [product,piece_pair,cell,pow_one,pow_one]
    exact le_prod hB.1
theorem cell_moves (A B : Submodule K L) (I : Ideal L) (u v i j : ℕ) :
    moves (List.replicate v B ++ List.replicate u A) (col I) (cell A B i j) =
    delta u v (ranks A B I) i j := by
  induction v generalizing i j with
  | zero =>
    simp only [List.replicate_zero,List.nil_append]
    induction u generalizing i with
    | zero => rfl
    | succ u ih =>
      rw [List.replicate_succ,moves_cons,show cell A B i j * A = cell A B (i+1) j
        by rw [cell,cell,pow_succ,mul_right_comm],ih,ih,delta_succ,row]
  | succ v ih =>
    rw [List.replicate_succ,List.cons_append,moves_cons,
      show cell A B i j * B = cell A B i (j+1) by rw [cell,cell,pow_succ,mul_assoc],ih,ih]
    unfold delta
    rw [Function.iterate_succ_apply' Atlas71.col,commute.iterate_left u]
    rfl
theorem diff_cell (A B : Submodule K L) (I : Ideal L) (n i j : ℕ) :
    moves (List.replicate n A) (col I) (cell A B i j) =
    diff^[n] (fun m => col I (cell A B m j)) i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,moves_cons,show cell A B i j * A = cell A B (i+1) j
      by rw [cell,cell,pow_succ,mul_right_comm],ih,ih,Function.iterate_succ_apply',diff]
open MvPolynomial Koala73.Geometry
variable {σ : Type*} [Finite σ]
local notation "R" => MvPolynomial σ K
variable {U : ι → Submodule K (MvPolynomial σ K)} {I J : Ideal (MvPolynomial σ K)}
variable {D E : Submodule K (MvPolynomial σ K)} {l r : List (Submodule K (MvPolynomial σ K))}
variable {n : ℕ}
variable [Infinite K] {g : MvPolynomial σ K}
theorem on_pair (ha : Ample D) (hD : Good D) (hE : Good E)
    (hl : ∀ A ∈ l, A = D ∨ A = E) (hd : dim I ≤ l.length) :
    ∃ k : ℕ, ∀ i j, k ≤ i → k ≤ j → moves l (col I) (cell D E i j) = symbol I l := by
  have he : ∀ A ∈ l, ∃ t, pencil D E t = A := by
    intro A h
    exact (hl _ h).elim (fun h' => ⟨false,h'.symm⟩) (fun h' => ⟨true,h'.symm⟩)
  obtain ⟨k,hk⟩ := High.uniform (symbol_fixed (pencil_good ha hD hE) he hd)
  refine ⟨k,fun i j hi hj => ?_⟩
  have hh := hk (pair i j) (by intro t;cases t;exact hi;exact hj)
  rw [piece_pair] at hh
  exact hh
theorem symbol_pair (ha : Ample D) (hD : Good D) (hE : Good E)
    {u v : ℕ} (hd : dim I ≤ u+v) :
    ∃ k : ℕ, ∀ i j, k ≤ i → k ≤ j →
      delta u v (ranks D E I) i j =
      symbol I (List.replicate v E ++ List.replicate u D) := by
  simp_rw [← cell_moves]
  apply on_pair ha hD hE _ (by simp;omega)
  intro A h
  rcases List.mem_append.mp h with hl|hr
  · exact .inr (List.mem_replicate.mp hl).2
  · exact .inl (List.mem_replicate.mp hr).2
end Atlas71.Multi
end
end

/- AtlasCapSymbol71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open AddMonoidAlgebra Module Finset
open scoped Classical
variable {K L ι : Type*} [Field K] [CommRing L] [Algebra K L] [Fintype ι]
variable {V : ι → Submodule K L} {A B : Submodule K L}
variable {I J H : Ideal L} {x y b : L} {i j m n : ℕ}
def Sharp (A B : Submodule K L) (b : L) :=
  b ∈ B ∧ b ≠ 0 ∧ ∀ i j x, b^j*x ∈ cell A B i j → x ∈ A^i
theorem Sharp.trim (hs : Sharp A B b) (hu : 1 ∈ B) (i : ℕ)
    (x : L) (hx : b*x ∈ A^i) : x ∈ A^i := by
  apply hs.2.2 i 1 x
  rw [pow_one,cell,pow_one]
  exact le_prod hu hx
theorem Sharp.cap (hs : Sharp A B b) [IsDomain L] (ha : Ample A) (hA : Good A)
    (hB : Good B) (j : ℕ) :
    ∃ c : ℕ, ∀ i, col (⊥ : Ideal L) (cell A B i j) - col ⊥ (A^i) ≤
      (j:ℤ)*col (Ideal.span {b}) (A^(i+c)) := by
  have := hA.2
  have := hB.2
  obtain ⟨c,hc⟩ := ha _ (hB.pow j).2
  refine ⟨c,fun i => ?_⟩
  have := (hA.pow i).2
  have := (hA.pow (i+c)).2
  have hn : NZ ⊥ (b^j) := fun x h => (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hs.2.1)
  have ht : ∀ x ∈ A^i, b^j*x ∈ cell A B i j := by
    intro x hx;rw [mul_comm]
    exact Submodule.mul_mem_mul hx (B.pow_mem_pow hs.1 j)
  have he := col_diff hn ht (by
    simp only [Submodule.restrictScalars_bot,bot_sup_eq]
    exact hs.2.2 i j)
  rw [bot_sup_eq] at he
  rw [← he]
  refine (col_mono _ ?_).trans (col_power b (hs.trim hB.1 (i+c)) j)
  rw [pow_add]
  exact Submodule.mul_le.mpr fun _ hx _ hy => Submodule.mul_mem_mul hx (hc hy)
theorem scale_coeff {f : ℕ → ℤ} {r : ℤ} (h : Coeff f n r) (a : ℤ) :
    Coeff (fun m => a*f m) n (a*r) := by
  obtain ⟨k,hk⟩ := h
  have he (u m : ℕ) : diff^[u] (fun m => a*f m) m = a*diff^[u] f m := by
    induction u generalizing m with
    | zero => rfl
    | succ u ih => rw [Function.iterate_succ_apply',diff,ih,ih,
        Function.iterate_succ_apply',diff,mul_sub]
  exact ⟨k,fun m hm => (he _ _).trans (congrArg _ (hk _ hm))⟩
theorem cell_jump (A B : Submodule K L) (I : Ideal L) (n k r : ℕ) {s : ℤ}
    (h : ∀ i j, k ≤ i → k ≤ j → moves (B::List.replicate n A) (col I) (cell A B i j) = s) :
    Coeff (fun m => col I (cell A B m (k+r)) - col I (cell A B m k)) n (r*s) := by
  have aux (a u i : ℕ) : diff^[u] (fun m => col I (cell A B m a) - col I (cell A B m k)) i =
      moves (List.replicate u A) (col I) (cell A B i a) -
      moves (List.replicate u A) (col I) (cell A B i k) := by
    rw [diff_cell,diff_cell]
    induction u generalizing i with
    | zero => rfl
    | succ u ih => simp only [Function.iterate_succ_apply',diff,ih];omega
  refine ⟨k,?_⟩
  intro i hi
  rw [aux]
  induction r with
  | zero => simp
  | succ r ih =>
    have hr := h i (k+r) hi (by omega)
    rw [moves_cons,show cell A B i (k+r) * B = cell A B i (k+r+1)
      by rw [cell,cell,pow_succ,mul_assoc]] at hr
    rw [← add_assoc,Nat.cast_succ,add_mul,one_mul]
    omega
theorem NZ.bot [IsDomain L] (h : b ≠ 0) : NZ ⊥ b :=
  fun _ hx => (mul_eq_zero.mp hx).resolve_left h
open MvPolynomial Koala73.Geometry
variable {σ : Type*} [Finite σ]
local notation "R" => MvPolynomial σ K
variable {U : ι → Submodule K (MvPolynomial σ K)} {I J : Ideal (MvPolynomial σ K)}
variable {D E : Submodule K (MvPolynomial σ K)} {l r : List (Submodule K (MvPolynomial σ K))}
variable {n : ℕ}
variable [Infinite K] {g : MvPolynomial σ K}
theorem Sharp.symbol (hs : Sharp D E g) (ha : Ample D) (hD : Good D) (hE : Good E)
    (hd : dim (⊥ : Ideal R) ≤ n+1) :
    symbol ⊥ (E::List.replicate n D) = symbol (Ideal.span {g}) (List.replicate n D) := by
  have hz := NZ.bot hs.2.1
  have hp := hz.cut_dim hd
  rw [bot_sup_eq] at hp
  refine le_antisymm ?_ ?_
  · let s := Multi.symbol (⊥ : Ideal R) (E::List.replicate n D)
    let t := Multi.symbol (Ideal.span {g}) (List.replicate n D)
    obtain ⟨k,hk⟩ := on_pair (I:=⊥) (l:=E::List.replicate n D) ha hD hE (by
      intro A h;rcases List.mem_cons.mp h with h|h
      · exact .inr h
      · exact .inl (List.mem_replicate.mp h).2) (by simpa using hd)
    have h (r : ℕ) : (r:ℤ)*s ≤ ((k+r : ℕ):ℤ)*t := by
      obtain ⟨a,ha'⟩ := hs.cap ha hD hE (k+r)
      have h₀ := cell_jump D E ⊥ n k r hk
      have h₁ := scale_coeff (Coeff_shift (pure_symbol _ hD ha hp) a) ((k+r : ℕ):ℤ)
      refine h₀.compare h₁ ⟨0,fun i _ => ?_⟩
      have := hD.2
      have := hE.2
      have hi : D^i ≤ cell D E i k := le_prod (hE.pow k).1
      exact (sub_le_sub_left (col_mono ⊥ hi) _).trans (ha' i)
    suffices s ≤ t from this
    have hq := h (((k:ℤ)*t).toNat+1)
    rw [Nat.cast_add k,add_mul (k:ℤ)] at hq
    by_contra! ht
    have h₂ := mul_le_mul_of_nonneg_left (show t+1 ≤ s by omega)
      (Nat.cast_nonneg (α:=ℤ) (((k:ℤ)*t).toNat+1))
    rw [mul_add,mul_one] at h₂
    omega
  · have hc := hz.symbol_cut (ProperList.replicate hD n) (by simpa using hd) hE hs.1
    simpa only [bot_sup_eq] using hc
end Atlas71.Multi
end
end

/- AtlasMonge71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Module MvPolynomial Koala73.Geometry
open scoped Classical
universe uK
variable {σ K L : Type uK} [Field K] [Field L] [Algebra K L]
local notation "R" => MvPolynomial σ K
variable {A B : Submodule K (MvPolynomial σ K)} {φ : MvPolynomial σ K →ₐ[K] L} {c : L} {n : ℕ}
variable [Finite σ] [Infinite K]
theorem pair_degree (hm : RationalModel φ) (ha : Ample A) (hA : Good A)
    (hB : Good B) (hx : ∀ i, MvPolynomial.X i ∈ A) (hy : ∀ i, MvPolynomial.X i ∈ B)
    {u v : ℕ} (hg : Growth (Rk (A.map φ.toLinearMap)) (u+v))
    (hd : dim (⊥ : Ideal R) ≤ u+v) :
    ∃ r : ℕ, Degree (H (A.map φ.toLinearMap) (B.map φ.toLinearMap)) u v r ∧
      mixed (⊥ : Ideal R) (List.replicate v B ++ List.replicate u A) = r := by
  have h₁ : (1:L) ∈ A.map φ.toLinearMap := ⟨1,hA.1,map_one φ⟩
  have h₂ : (1:L) ∈ B.map φ.toLinearMap := ⟨1,hB.1,map_one φ⟩
  have := hA.2
  have := hB.2
  obtain ⟨r,_,hr⟩ := degree_exists h₁ h₂
    (hm.cover h₁ (fun i => Submodule.mem_map_of_mem (hx i)))
    (hm.cover h₂ (fun i => Submodule.mem_map_of_mem (hy i))) u v hg
  refine ⟨r,hr,?_⟩
  obtain ⟨k,hk⟩ := symbol_pair ha hA hB hd
  obtain ⟨t,ht⟩ := hr
  have he := scaled_table hm one_ne_zero A B
  rw [scaled_plain] at he
  rw [he] at ht
  have h := (hk (t+k) (t+k) (by omega) (by omega)).symm.trans
    (ht _ _ (by omega) (fun _ => by omega) (fun _ => by omega))
  rw [mixed,h,Int.cast_natCast]
theorem mixed_index_gen (hm : RationalModel φ) (hA : Good A) (hB : Good B)
    (hx : ∀ i, MvPolynomial.X i ∈ A) (hy : ∀ i, MvPolynomial.X i ∈ B)
    (hg : Growth (Rk (A.map φ.toLinearMap)) (n+2))
    (hd : dim (⊥ : Ideal R) ≤ n+2) :
    mixed (⊥ : Ideal R) (List.replicate (n+2) A) *
      mixed (⊥ : Ideal R) (B::B::List.replicate n A) ≤
      mixed (⊥ : Ideal R) (B::List.replicate (n+1) A) ^ 2 := by
  have h₁ : (1:L) ∈ A.map φ.toLinearMap := ⟨1,hA.1,map_one φ⟩
  have h₂ : (1:L) ∈ B.map φ.toLinearMap := ⟨1,hB.1,map_one φ⟩
  have := hA.2
  have := hB.2
  have hf (u v : ℕ) := pair_degree hm (ample_coords hA.1 hx) hA hB hx hy (u:=u) (v:=v)
  obtain ⟨r,hr,pr⟩ := hf (u:=n+2) (v:=0) hg hd
  obtain ⟨s,hs,ps⟩ := hf (u:=n+1) (v:=1) hg hd
  obtain ⟨t,ht,pt⟩ := hf (u:=n) (v:=2) hg hd
  have he := mixed_index h₁ h₂
    (hm.cover h₁ (fun i => Submodule.mem_map_of_mem (hx i)))
    (hm.cover h₂ (fun i => Submodule.mem_map_of_mem (hy i))) n 0 hg hr hs ht
  simp only [List.replicate_succ,List.replicate_zero,List.nil_append,List.cons_append] at pr ps pt ⊢
  rw [pr,pt,ps]
  exact_mod_cast he
theorem mixed_index_any (hm : RationalModel φ) (hA : Good A) (hB : Good B)
    (hx : ∀ i, MvPolynomial.X i ∈ A) (hg : Growth (Rk (A.map φ.toLinearMap)) (n+2))
    (hd : dim (⊥ : Ideal R) ≤ n+2) :
    mixed (⊥ : Ideal R) (List.replicate (n+2) A) *
      mixed (⊥ : Ideal R) (B::B::List.replicate n A) ≤
      mixed (⊥ : Ideal R) (B::List.replicate (n+1) A) ^ 2 := by
  have hy : ∀ i, MvPolynomial.X i ∈ A*B := fun i => le_prod hB.1 (hx i)
  have h := mixed_index_gen hm hA (hA.mul hB) hx hy hg hd
  have hl := ProperList.replicate hA n
  have hs : dim (⊥ : Ideal R) ≤ (A::List.replicate n A).length+1 := by simpa using hd
  have hb : dim (⊥ : Ideal R) ≤ (B::List.replicate n A).length+1 := by simpa using hd
  have ht : dim (⊥ : Ideal R) ≤ (A*B::List.replicate n A).length+1 := by simpa using hd
  simp only [List.replicate_succ] at h ⊢
  rw [mixed_mul (hl.cons (hA.mul hB)) ht hA hB,
    mixed_perm ((hl.cons (hA.mul hB)).cons hA) (by simpa using hd) (List.Perm.swap _ _ _),
    mixed_perm ((hl.cons (hA.mul hB)).cons hB) (by simpa using hd) (List.Perm.swap _ _ _),
    mixed_mul (hl.cons hA) hs hA hB,mixed_mul (hl.cons hB) hb hA hB,
    mixed_perm ((hl.cons hB).cons hA) (by simpa using hd) (List.Perm.swap _ _ _)] at h
  linarith only [h]
end Atlas71.Multi
end
end

/- AtlasBill71 -/
section
set_option maxHeartbeats 1250000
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
def fee (A : Submodule K R) (S : List (Ideal R)) := (S.map (fun P => deg P A)).sum
omit [Infinite K] in
theorem fee_eq {S : List (Ideal R)} (h : ∀ P ∈ S, dim P = n) (D : Submodule K R) :
    fee D S = (S.map (fun P => mixed P (List.replicate n D))).sum := by
  unfold fee
  congr 1
  apply List.map_congr_left
  intro P hP
  rw [deg,h P hP]
structure Stage (A B : Submodule K R) (I : Ideal R) (n : ℕ) (d : ℕ → ℕ) : Prop where
  good : Good A
  ample : Ample A
  finite : Module.Finite K B
  free : ∃ z ∈ B, NZ I z
  dim_le : dim I ≤ n
  motion : Motion A B I n d
  positive : ∀ i ≤ n, 0 < d i
variable {d : ℕ → ℕ}
theorem Stage.dim_deg (p : Stage D E I n d) : dim I = n ∧ deg I D = d 0 :=
  have := p.finite
  p.motion.identity p.good p.ample p.free p.dim_le (p.positive _ (Nat.zero_le _))
omit [Infinite K] in
theorem Stage.advance (p : Stage D E I (n+1) d) (hf : ∃ z ∈ E, NZ J z)
    (hd : dim J ≤ n) (h : RankStep D E I J) :
    Stage D E J n (fun i => d (i+1)) :=
  ⟨p.good,p.ample,p.finite,hf,hd,p.motion.step h,fun i hi => p.positive _ (by omega)⟩
theorem Stage.next (p : Stage D E I (n+1) d) :
    ∃ J S, OrbitStep D E I J n S ∧ Stage D E J n (fun i => d (i+1)) := by
  have := p.finite
  obtain ⟨J,S,h⟩ := orbit_step p.good p.ample p.dim_le p.free
  exact ⟨J,S,h,p.advance h.free h.dim_le h.rank⟩
theorem Stage.bill (p : Stage D E I (n+1) d) {S : List (Ideal R)}
    (q : OrbitStep D E I J n S) {M : Submodule K R} (hM : Good M) (hE : E ≤ M) :
    fee D S + (d 1:ℚ) ≤ mixed I (M::List.replicate n D) := by
  have h := q.globals _ (ProperList.replicate p.good n) (by simp) _ hM hE
  obtain ⟨hd,hj⟩ := (p.advance q.free q.dim_le q.rank).dim_deg
  rw [deg,hd] at hj
  rw [fee_eq (fun P hP => (q.has P hP).2.2.2) D,← hj]
  exact h
theorem Stage.budget (p : Stage D E I (n+1) d) {S : List (Ideal R)}
    (q : OrbitStep D E I J n S) (hE : E ≤ D) :
    fee D S ≤ (d 0:ℚ) - (d 1:ℚ) := by
  obtain ⟨hd,hu⟩ := p.dim_deg
  rw [deg,hd,List.replicate_succ] at hu
  exact le_sub_iff_add_le.mpr ((p.bill q p.good hE).trans_eq hu)
theorem Stage.initial (hD : Good D) (ha : Ample D) (he : E ≠ ⊥) [Module.Finite K E]
    (hd : dim (⊥ : Ideal R) ≤ n) (h : Motion D E ⊥ n d)
    (hp : ∀ i ≤ n, 0 < d i) : Stage D E ⊥ n d := by
  obtain ⟨b,hb,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot he
  exact ⟨hD,ha,inferInstance,⟨b,hb,NZ.bot hn⟩,hd,h,hp⟩
end Atlas71.Multi
end
end
end Twice
