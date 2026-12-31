import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Plane.Cubic
open Finset Module
open scoped Classical
section
set_option maxHeartbeats 900000
structure Filtered (k R : Type) [Field k] [CommRing R] [Algebra k R] where
  W : ℕ → Submodule k R
  finite : ∀ n, Module.Finite k (W n)
  mono : Monotone W
  one : (1:R) ∈ W 0
  mul : ∀ {n m : ℕ} {f g : R}, f ∈ W n → g ∈ W m → f*g ∈ W (n+m)
  all : ∀ f : R, ∃ (n : ℕ) (u : R), IsUnit u ∧ u*f ∈ W n

variable {k R : Type} [Field k] [CommRing R] [Algebra k R]
  {α ι : Type*}

def Tests (W : Filtered k R) (Λ : Finset α) (I : Finset ι)
    (φ : α → R →ₐ[k] k) (hit : ι → α → Prop) : Prop :=
  ∀ Γ ⊆ Λ, 1 < Γ.card → ∀ S ⊆ I, S.card ≤ 132162 →
    (∀ i ∈ S, ∀ z ∈ Γ, hit i z) → ∀ i ∈ I, (∃ z ∈ Γ, ¬hit i z) →
    ∃ F ∈ W.W (132163-S.card), ∀ z ∈ Γ, hit i z ↔ φ z F = 0

def Free (W : Filtered k R) (Λ : Finset α) (φ : α → R →ₐ[k] k) : Prop :=
  ∀ (P : Ideal R), P.IsPrime → P.height ≤ 2 → ∀ z∈Λ, ∃ f ∈ W.W 2, φ z f = 0 ∧ f ∉ P

def Growth (W : Filtered k R) (C : ℕ) : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, 6 * finrank k (W.W n) ≤ C * (n+M)^3

end
section
variable {k R : Type} [Field k] [CommRing R] [Algebra k R]
  {K ι : Type*} {W : Filtered k R} {Λ Γ : Finset K} {I : Finset ι} {hit : ι → K → Prop}
  {φ : K → R →ₐ[k] k} {P : Ideal R}
set_option maxHeartbeats 1400000
private theorem sum_card_indicator {α : Type*} (P : α → Prop) (A : Finset α) :
      (A.filter P).card = ∑ a ∈ A, if P a then 1 else 0 := by
    simpa using (Finset.natCast_card_filter (R := ℕ) P A)

private theorem flip_count (Γ : Finset K) (J : Finset ι) (hit : ι → K → Prop) :
    ∑ z ∈ Γ, (J.filter fun i => hit i z).card =
      ∑ i ∈ J, (Γ.filter (hit i)).card := by
  simp_rw [sum_card_indicator]
  exact Finset.sum_comm

theorem Tests.cut
    (htest : Tests W Λ I φ hit) (hh : Γ ⊆ Λ)
    (hp : ∀ z∈Γ, P ≤ RingHom.ker (φ z))
    (hN : I.card ≤ 262144)
    (hA : ∀ z ∈ Λ, 178304 ≤ (I.filter fun i => hit i z).card)
    (hd : ∀ z ∈ Λ, ∀ w ∈ Λ, z ≠ w → (I.filter fun i => hit i z ∧ hit i w).card ≤ 132162)
    (ht : 1 < Γ.card) :
    ∃ (b : ℕ) (f : R) (T : Finset K), 0<b ∧ f ∈ W.W b ∧ f ∉ P ∧ T ⊆ Γ ∧
      (∀ z ∈ T, φ z f=0) ∧ Γ.card*b ≤ 194310*T.card := by
  let S := I.filter fun i => ∀ z ∈ Γ, hit i z
  let J := I \ S
  have hs : S ⊆ I := filter_subset _ _
  have hall (i : ι) (hi : i ∈ S) : ∀ z ∈ Γ, hit i z := (mem_filter.mp hi).2
  have hc : S.card ≤ 132162 := by
    obtain ⟨z,hz,w,hw,ne⟩ := one_lt_card.mp ht
    refine (card_le_card ?_).trans (hd z (hh hz) w (hh hw) ne)
    exact fun i hi => mem_filter.mpr ⟨hs hi,hall i hi z hz,hall i hi w hw⟩
  have hlarge (z : K) (hz : z ∈ Γ) :
      178304 - S.card ≤ (J.filter fun i => hit i z).card := by
    have hsub : (I.filter fun i => hit i z) ⊆ S ∪ (J.filter fun i => hit i z) := by
      intro i hi
      obtain ⟨a,b⟩ := mem_filter.mp hi
      by_cases t : i ∈ S
      · exact mem_union_left _ t
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨a,t⟩,b⟩)
    have hh := ((hA z (hh hz)).trans (card_le_card hsub)).trans (card_union_le _ _)
    omega
  have hj : J.card ≤ 262144 := (card_le_card sdiff_subset).trans hN
  have good : ∃ i∈J, Γ.card*(132163-S.card) ≤ 194310*(Γ.filter (hit i)).card := by
    obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < Γ.card)
    have hj' : J.Nonempty := card_pos.mp (lt_of_lt_of_le
      (show 0 < 178304-S.card by omega) ((hlarge z hz).trans (card_filter_le ..)))
    by_contra! he
    apply lt_irrefl (194310*(Γ.card*(178304-S.card)))
    calc
      _ = 194310 * ∑ _z ∈ Γ, (178304-S.card) := by rw [sum_const,smul_eq_mul]
      _ ≤ 194310 * ∑ z ∈ Γ, (J.filter fun i => hit i z).card :=
        Nat.mul_le_mul_left _ (sum_le_sum hlarge)
      _ = ∑ i ∈ J, 194310*(Γ.filter (hit i)).card := by rw [flip_count,mul_sum]
      _ < ∑ _i ∈ J, Γ.card*(132163-S.card) := Finset.sum_lt_sum_of_nonempty hj' he
      _ = Γ.card*(J.card*(132163-S.card)) := by rw [sum_const,smul_eq_mul]; ring
      _ ≤ Γ.card*(194310*(178304-S.card)) := Nat.mul_le_mul_left _ <|
        (Nat.mul_le_mul_right _ hj).trans (by omega)
      _ = _ := by ring
  obtain ⟨i,hi,hi'⟩ := good
  obtain ⟨hiI,hiS⟩ := mem_sdiff.mp hi
  have hm : ∃ z∈Γ, ¬hit i z := by
    by_contra! hn
    exact hiS (mem_filter.mpr ⟨hiI,hn⟩)
  obtain ⟨f,hf,test⟩ := htest Γ hh ht S hs hc hall i hiI hm
  obtain ⟨z,hz,hn⟩ := hm
  exact ⟨_,f,Γ.filter (hit i),by omega,hf,
    fun h => hn ((test z hz).mpr (RingHom.mem_ker.mp (hp z hz h))),filter_subset ..,
    fun z hz => (test z (mem_filter.mp hz).1).mp (mem_filter.mp hz).2,hi'⟩

end
end Aster71.Plane.Cubic
end
noncomputable section
namespace Aster71.Plane.Cubic.Filtered
open Finset Module
open scoped Classical
section
variable {k R : Type} [Field k] [CommRing R] [Algebra k R]
  {ι : Type*} [Fintype ι]
variable (W : Filtered k R)
set_option maxHeartbeats 1700000
set_option maxRecDepth 13000
def sectionMap (P : Ideal R) (n : ℕ) : W.W n →ₗ[k] R ⧸ P :=
  (Ideal.Quotient.mkₐ k P).toLinearMap.comp (W.W n).subtype

def layer (P : Ideal R) (n : ℕ) : Submodule k (R ⧸ P) :=
  LinearMap.range (W.sectionMap P n)

instance layer_fin (P : Ideal R) (n : ℕ) : Module.Finite k (W.layer P n) := by
  haveI := W.finite n
  unfold layer
  infer_instance

def width (P : Ideal R) (n : ℕ) := finrank k (W.layer P n)

theorem width_mono (P : Ideal R) : Monotone (W.width P) := by
  intro m n hm
  refine Submodule.finrank_mono (s:=W.layer P m) (t:=W.layer P n) ?_
  rintro _ ⟨f,rfl⟩
  exact ⟨⟨f,W.mono hm f.2⟩,rfl⟩

theorem width_le (P : Ideal R) (n : ℕ) : W.width P n ≤ finrank k (W.W n) := by
  haveI := W.finite n
  exact (W.sectionMap P n).finrank_range_le

theorem rank_slice (P : Ideal R) (hp : P.IsPrime)
    (Q : ι → Ideal R) (hq : ∀ i, (Q i).IsPrime) (hle : ∀ i, P ≤ Q i)
    (w : ι → R) (hw : ∀ i, w i ∉ Q i) (hw' : ∀ i j, i≠j → w i∈Q j)
    (hfit : ∀ i, ∃ d : ℕ, w i ∈ W.W d)
    {f : R} {b : ℕ} (hf : f ∈ W.W b) (hn : f ∉ P) (hf' : ∀ i, f ∈ Q i) :
    ∃ c : ℕ, ∀ n : ℕ, (∑ i, W.width (Q i) n)+ W.width P (n+c) ≤ W.width P (n+c+b) := by
  choose d hd using hfit
  let c := univ.sup d
  have hc (i : ι) : w i ∈ W.W c := W.mono (le_sup (mem_univ i)) (hd i)
  refine ⟨c,fun n => ?_⟩
  let B := W.layer P (n+c+b)
  let C := W.layer P (n+c)
  let H (i : ι) := W.layer (Q i) n
  let π (i : ι) := Ideal.Quotient.factorₐ k (hle i)
  let T : B →ₗ[k] (∀ i, R ⧸ (Q i)) :=
    LinearMap.pi fun i => (π i).toLinearMap.comp B.subtype
  let L : (∀ i, H i) →ₗ[k] (∀ i, R ⧸ (Q i)) :=
    LinearMap.pi fun i =>
      ((LinearMap.mulLeft k (Ideal.Quotient.mk (Q i) (w i))).comp (H i).subtype).comp
        (LinearMap.proj i)
  have hL : Function.Injective L := by
    intro u v h
    funext i
    apply Subtype.ext
    haveI := hq i
    have ne : Ideal.Quotient.mk (Q i) (w i) ≠ 0 :=
      fun he => hw i (Ideal.Quotient.eq_zero_iff_mem.mp he)
    exact mul_left_cancel₀ ne (congrFun h i)
  have hrow : LinearMap.range L ≤ LinearMap.range T := by
    rintro _ ⟨u,rfl⟩
    have hpre (i : ι) : ∃ f : R, f ∈ W.W n ∧ Ideal.Quotient.mk (Q i) f = (u i).1 := by
      obtain ⟨r,hr⟩ := (u i).2
      exact ⟨r,r.2,hr⟩
    choose r hr he using hpre
    have hm : (∑ i, w i*r i) ∈ W.W (n+c+b) := by
      refine (W.W _).sum_mem fun i _ => ?_
      exact W.mono (by omega : c+n≤n+c+b) (W.mul (hc i) (hr i))
    refine ⟨⟨_,⟨⟨_,hm⟩,rfl⟩⟩,?_⟩
    funext i
    change Ideal.Quotient.mk (Q i) (∑ j,w j*r j)=Ideal.Quotient.mk (Q i) (w i)*(u i).1
    rw [map_sum,Fintype.sum_eq_single i,map_mul,he]
    intro j hj
    rw [map_mul,Ideal.Quotient.eq_zero_iff_mem.mpr (hw' j i hj),zero_mul]
  let M : C →ₗ[k] B :=
    ((LinearMap.mulLeft k (Ideal.Quotient.mk P f)).comp C.subtype).codRestrict B
      (fun v => by
        obtain ⟨r,hr⟩ := v.2
        have hm : f*r.1 ∈ W.W (n+c+b) :=
          W.mono (by omega : b+(n+c) ≤ n+c+b) (W.mul hf r.2)
        refine ⟨⟨_,hm⟩,?_⟩
        change Ideal.Quotient.mk P (f*r.1)=Ideal.Quotient.mk P f*v.1
        rw [map_mul]
        exact congrArg (Ideal.Quotient.mk P f * ·) hr)
  have hM : Function.Injective M := by
    intro u v huv
    apply Subtype.ext
    have hn' : Ideal.Quotient.mk P f ≠ 0 :=
      fun he => hn (Ideal.Quotient.eq_zero_iff_mem.mp he)
    exact mul_left_cancel₀ hn' (congrArg Subtype.val huv)
  have hker : LinearMap.range M ≤ LinearMap.ker T := by
    rintro _ ⟨u,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext i
    change π i (Ideal.Quotient.mk P f * u.1) = 0
    have he : π i (Ideal.Quotient.mk P f)=0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hf' i)
    rw [map_mul,he,zero_mul]
  have h₁ := Submodule.finrank_mono hrow
  have h₂ := Submodule.finrank_mono hker
  rw [LinearMap.finrank_range_of_inj hL,Module.finrank_pi_fintype] at h₁
  rw [LinearMap.finrank_range_of_inj hM] at h₂
  exact (Nat.add_le_add h₁ h₂).trans T.finrank_range_add_finrank_ker.le

end
section
variable {k R : Type} [Field k] [CommRing R] [Algebra k R]
variable (W : Filtered k R)
set_option maxHeartbeats 1500000
private theorem witness {α : Type*} [Fintype α] (φ : α → R →ₐ[k] k)
    (hi : Function.Injective φ) (i : α) :
    ∃ w : R, φ i w = 1 ∧ ∀ j : α, j ≠ i → φ j w = 0 := by
  have step (j : α) : ∃ r : R, φ i r = 1 ∧ (j ≠ i → φ j r = 0) := by
    by_cases hj : j=i
    · exact ⟨1,map_one _,fun h => (h hj).elim⟩
    have hn : ∃ r : R, φ i r ≠ φ j r := by
      by_contra! h
      exact hj (hi (AlgHom.ext h)).symm
    obtain ⟨r,hr⟩ := hn
    refine ⟨(φ i r-φ j r)⁻¹ • (r-algebraMap k R (φ j r)),?_,fun _ => ?_⟩
    · simpa [Algebra.smul_def] using inv_mul_cancel₀ (sub_ne_zero.mpr hr)
    · simp
  choose r hr hz using step
  refine ⟨∏ j,r j, by simp [hr],?_⟩
  intro j hj
  rw [map_prod]
  exact prod_eq_zero (mem_univ j) (hz j hj)

variable {α : Type*}

theorem point_rank (P : Ideal R) (φ : α → R →ₐ[k] k) (Γ : Finset α)
    (hi : Set.InjOn φ ↑Γ)
    (hp : ∀ z∈Γ, P ≤ RingHom.ker (φ z)) :
    ∃ c : ℕ, Γ.card ≤ W.width P c := by
  let ψ : Γ → R →ₐ[k] k := fun z => φ z.val
  have hi' : Function.Injective ψ :=
    fun z w e => Subtype.ext (hi z.2 w.2 e)
  have start (i : Γ) : ∃ (r : R) (n : ℕ), ψ i r = 1 ∧ (∀ j : Γ, j ≠ i → ψ j r = 0) ∧ r ∈ W.W n := by
    obtain ⟨v,hv,hz⟩ := witness ψ hi' i
    obtain ⟨n,u,hu,hr⟩ := W.all v
    refine ⟨_,n,?_,?_,(W.W n).smul_mem (ψ i u)⁻¹ hr⟩
    · rw [map_smul,map_mul,hv,mul_one,smul_eq_mul]
      exact inv_mul_cancel₀ (hu.map (ψ i)).ne_zero
    · intro j hj
      rw [map_smul,map_mul,hz j hj,mul_zero,smul_zero]
  choose w d hw hz hd using start
  let c := univ.sup d
  have hc (z : Γ) : w z ∈ W.W c := W.mono (le_sup (mem_univ z)) (hd z)
  let v (z : Γ) : W.layer P c := ⟨Ideal.Quotient.mk P (w z),⟨⟨w z,hc z⟩,rfl⟩⟩
  have hl : LinearIndependent k v := by
    refine Fintype.linearIndependent_iff.mpr ?_
    intro a ha i
    have e : (∑ z,a z • w z) ∈ P := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change Ideal.Quotient.mkₐ k P (∑ z,a z • w z) = 0
      rw [map_sum]
      simp_rw [map_smul]
      simpa only [v,map_sum,map_smul,LinearMap.map_zero] using!
        congrArg (W.layer P c).subtype ha
    have et : ψ i (∑ z,a z • w z) = 0 :=
      RingHom.mem_ker.mp (hp i.1 i.2 e)
    rw [map_sum,Fintype.sum_eq_single i,map_smul,hw,smul_eq_mul,mul_one] at et
    · exact et
    · intro j hj
      rw [map_smul,hz j i (Ne.symm hj),smul_zero]
  exact ⟨c,by simpa only [Fintype.card_coe,width] using hl.fintype_card_le_finrank⟩

end
end Aster71.Plane.Cubic.Filtered
end
noncomputable section
namespace Aster71.Plane.Cubic
section
set_option maxHeartbeats 1600000
private theorem power_step (x y b d : ℕ) (h : x≤y) (ht : y≤x+b) :
    y^(d+1) ≤ x^(d+1)+(d+1)*b*y^d := by
  induction d with
  | zero => simpa using ht
  | succ d ih =>
    calc
      y^(d+1+1) = y^(d+1)*y := pow_succ .. 
      _ ≤ (x^(d+1)+(d+1)*b*y^d)*y := Nat.mul_le_mul_right _ ih
      _ = x^(d+1)*y+(d+1)*b*y^(d+1) := by ring
      _ ≤ x^(d+1)*(x+b)+(d+1)*b*y^(d+1) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ ht) _
      _ = x^(d+2)+b*x^(d+1)+(d+1)*b*y^(d+1) := by ring
      _ ≤ x^(d+2)+b*y^(d+1)+(d+1)*b*y^(d+1) :=
        Nat.add_le_add_right (Nat.add_le_add_left
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)) _) _
      _ = _ := by ring

theorem layer_sum {A B b d c : ℕ} {r : ℕ → ℕ} (hb : 0<b)
    (h : ∀ n : ℕ, A*b*n^d+B*r (n+c) ≤ B*r (n+c+b)) :
    ∀ n : ℕ, A*n^(d+1) ≤ (d+1)*B*r (n+(c+b)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hz : A*(n-b)^(d+1) ≤ (d+1)*B*r (n+c) := by
      by_cases hn : b ≤ n
      · have h₀ := ih (n-b) (by omega)
        rwa [show n-b+(c+b)=n+c by omega] at h₀
      · simp [Nat.sub_eq_zero_of_le (by omega : n≤b)]
    calc
      A*n^(d+1) ≤ A*((n-b)^(d+1)+(d+1)*b*n^d) :=
        Nat.mul_le_mul_left _ (power_step _ _ _ d (Nat.sub_le ..) (by omega))
      _ = A*(n-b)^(d+1)+(d+1)*(A*b*n^d) := by ring
      _ ≤ (d+1)*B*r (n+c)+(d+1)*(A*b*n^d) := Nat.add_le_add_right hz _
      _ = (d+1)*(A*b*n^d+B*r (n+c)) := by ring
      _ ≤ (d+1)*(B*r (n+c+b)) := Nat.mul_le_mul_left _ (h n)
      _ = _ := by rw [add_assoc n c b, mul_assoc]

theorem cube_limit {A B c : ℕ} (h : ∀ n : ℕ, A*n^3 ≤ B*(n+c)^3) : A≤B := by
  let n := B*(3*c+3*c^2+c^3)+1
  have hn : 1 ≤ n := by unfold n; omega
  have hm : n ≤ n^2 := by simpa [pow_two] using Nat.mul_le_mul_left n hn
  have hq : (n+c)^3 ≤ n^3+(3*c+3*c^2+c^3)*n^2 := by
    calc
      (n+c)^3 = n^3+3*c*n^2+3*c^2*n+c^3*1 := by ring
      _ ≤ n^3+3*c*n^2+3*c^2*n^2+c^3*n^2 :=
        Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ hm) _)
          (Nat.mul_le_mul_left _ (hn.trans hm))
      _ = _ := by ring
  by_contra! he
  have ha : (B+1)*n^3 ≤ B*(n^3+(3*c+3*c^2+c^3)*n^2) :=
    (Nat.mul_le_mul_right _ he).trans ((h n).trans (Nat.mul_le_mul_left _ hq))
  have hb : n*n^2 ≤ (B*(3*c+3*c^2+c^3))*n^2 := by
    rw [add_mul,one_mul,mul_add,←mul_assoc] at ha
    rw [←pow_succ']
    exact Nat.le_of_add_le_add_left ha
  have hp : 0 < n^2 := pow_pos hn _
  have := Nat.le_of_mul_le_mul_right hb hp
  unfold n at this
  omega

end
section
open Finset Module
open scoped Classical
variable {k R : Type} [Field k] [CommRing R] [Algebra k R]
  {α : Type*} {φ : α → R →ₐ[k] k}
  {W : Filtered k R} {P : Ideal R} {Γ T : Finset α}
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
private theorem separate {A : Type} [CommRing A] (I : Ideal A)
    (S : Finset (Ideal A)) (hs : ∀ P ∈ S, P ∈ I.minimalPrimes) (P : Ideal A) (hp : P∈S) :
    ∃ w : A, w ∉ P ∧ ∀ Q ∈ S, Q ≠ P → w ∈ Q := by
  classical
  have hn : ¬ (S.erase P).inf id ≤ P := by
    intro h
    obtain ⟨Q,hQ,hQP⟩ := (hs P hp).1.1.inf_le'.mp h
    obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hQ
    exact hne (le_antisymm hQP ((hs P hp).2 (hs Q hmem).1 hQP))
  obtain ⟨w,hw,hout⟩ := Set.not_subset.mp
    (show ¬ (↑((S.erase P).inf id) : Set A) ⊆ ↑P from hn)
  refine ⟨w,hout,fun Q hQ hne => ?_⟩
  exact (Finset.inf_le (f:=id) (Finset.mem_erase.mpr ⟨hne,hQ⟩) :
    (S.erase P).inf id ≤ Q) hw

def Lower (W : Filtered k R) (P : Ideal R) (Γ : Finset α) (d C : ℕ) : Prop :=
  ∃ c : ℕ, ∀ n : ℕ, Γ.card*n^d ≤ C*W.width P (n+c)

theorem Lower.empty {d C : ℕ} (h : Γ=∅) : Lower W P Γ d C := by
  exact ⟨0,fun _ => by simp [h]⟩

theorem Lower.points (hp : ∀ z∈Γ, P ≤ RingHom.ker (φ z)) (hi : Set.InjOn φ ↑Γ) :
    Lower W P Γ 0 1 := by
  obtain ⟨c,hc⟩ := W.point_rank P φ Γ hi hp
  exact ⟨c,fun n => by simpa using hc.trans (W.width_mono P (Nat.le_add_left c n))⟩

theorem Lower.up [IsNoetherianRing R] {d C r b : ℕ} {f : R}
    (hp : P.IsPrime) (hh : ∀ z∈T, P ≤ RingHom.ker (φ z))
    (hf : f ∈ W.W b) (hn : f ∉ P) (hf' : ∀ z∈T, φ z f=0)
    (hb : 0 < b) (hcount : Γ.card*b ≤ r*T.card)
    (hchild : ∀ Q ∈ (P ⊔ Ideal.span ({f} : Set R)).minimalPrimes, ∀ A ⊆ T,
      (∀ z∈A, Q ≤ RingHom.ker (φ z)) → Lower W Q A d C) :
    Lower W P Γ (d+1) ((d+1)*(r*C)) := by
  let J := P ⊔ Ideal.span ({f} : Set R)
  let fin := Ideal.finite_minimalPrimes_of_isNoetherianRing R J
  let S := fin.toFinset
  let Q : S → Ideal R := fun i => i.val
  have hS (p : Ideal R) (h : p∈S) : p∈J.minimalPrimes := fin.mem_toFinset.mp h
  have hq (i : S) : (Q i).IsPrime := (hS _ i.2).1.1
  have hc (i : S) : P ≤ Q i ∧ f ∈ Q i := by
    obtain ⟨h₁,h₂⟩ := sup_le_iff.mp (hS _ i.2).1.2
    exact ⟨h₁,h₂ (Ideal.subset_span (Set.mem_singleton _))⟩
  have sep (i : S) : ∃ w : R, w ∉ Q i ∧ (∀ j : S, i ≠ j → w ∈ Q j) ∧
      ∃ m : ℕ, w ∈ W.W m := by
    obtain ⟨a,ha,ha'⟩ := separate J S hS _ i.2
    obtain ⟨m,u,hu,hm⟩ := W.all a
    refine ⟨u*a,?_,fun j hj => (Q j).mul_mem_left _ (ha' _ j.2
      (fun h => hj (Subtype.ext h.symm))),m,hm⟩
    intro he
    exact ha (((hq i).mem_or_mem he).resolve_left fun h => (hq i).ne_top
      (Ideal.eq_top_of_isUnit_mem _ h hu))
  choose w hw hw' hfit using sep
  obtain ⟨c,hc'⟩ := W.rank_slice P hp Q hq (fun i => (hc i).1) w hw hw' hfit hf hn
    (fun i => (hc i).2)
  let A (i : S) := T.filter fun z => Q i ≤ RingHom.ker (φ z)
  have hall : T.card ≤ ∑ i : S, (A i).card := by
    refine (card_le_card ?_).trans (card_biUnion_le)
    intro z hz
    haveI : (RingHom.ker (φ z)).IsPrime := RingHom.ker_isPrime _
    have hle : J ≤ RingHom.ker (φ z) := sup_le (hh z hz)
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr (hf' z hz))))
    obtain ⟨p,hm,hq'⟩ := Ideal.exists_minimalPrimes_le hle
    exact mem_biUnion.mpr ⟨⟨p,fin.mem_toFinset.mpr hm⟩,mem_univ _,mem_filter.mpr ⟨hz,hq'⟩⟩
  have hl (i : S) : Lower W (Q i) (A i) d C :=
    hchild _ (hS _ i.2) _ (filter_subset ..) (fun _ hz => (mem_filter.mp hz).2)
  choose l hl' using (show ∀ i : S, ∃ e : ℕ, ∀ n : ℕ, (A i).card*n^d ≤
    C*W.width (Q i) (n+e) from hl)
  let m := univ.sup l
  have hstep (n : ℕ) :
      T.card*n^d+C*W.width P (n+(m+c)) ≤ C*W.width P (n+(m+c)+b) := by
    rw [←add_assoc n m c]
    have ha : T.card*n^d ≤ C*(∑ i, W.width (Q i) (n+m)) := by
      refine (Nat.mul_le_mul_right _ hall).trans ?_
      rw [sum_mul,mul_sum]
      exact sum_le_sum fun i hi => (hl' i n).trans (Nat.mul_le_mul_left _ (W.width_mono _
        (Nat.add_le_add_left (le_sup hi) n)))
    refine (Nat.add_le_add_right ha _).trans ?_
    rw [←mul_add]
    exact Nat.mul_le_mul_left _ (hc' (n+m))
  refine ⟨m+c+b,layer_sum (d:=d) (b:=b) (c:=m+c) hb (fun n => ?_)⟩
  refine (Nat.add_le_add_right (Nat.mul_le_mul_right _ hcount) _).trans ?_
  have hu := Nat.mul_le_mul_left r (hstep n)
  simp only [mul_add,mul_assoc] at hu ⊢
  exact hu

end
section
open MvPolynomial
variable {k : Type} [Field k]
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
private abbrev Trio (k : Type) [Field k] := MvPolynomial (Fin 3) k

/-- Fix the first n coordinates and keep the other indeterminates. -/
private def freeze (x : Fin 3 → k) (n : ℕ) : Trio k →+* Trio k :=
  eval₂Hom C (fun i => if i.val<n then C (x i) else X i)

private theorem freeze_lt (x : Fin 3 → k) (j : Fin 3) {P : Ideal (Trio k)}
    (h : ∀ i : Fin 3, i.val≤j.val → X i - C (x i) ∈ P) :
    RingHom.ker (freeze x j.val) < P := by
  refine lt_of_le_not_ge ?_ ?_
  · have eq : (Ideal.Quotient.mk P).comp (freeze x j.val) = Ideal.Quotient.mk P := by
      apply MvPolynomial.ringHom_ext
      · intro a; simp [freeze]
      intro i
      rw [RingHom.comp_apply,freeze,eval₂Hom_X']
      split
      · rename_i hi
        exact (Ideal.Quotient.eq.mpr (h i hi.le)).symm
      rfl
    intro f hf
    rw [←Ideal.Quotient.eq_zero_iff_mem]
    rw [←eq,RingHom.comp_apply,RingHom.mem_ker.mp hf,map_zero]
  · intro hle
    have he := RingHom.mem_ker.mp (hle (h j le_rfl))
    rw [map_sub,freeze,eval₂Hom_X',if_neg (lt_irrefl _),eval₂Hom_C] at he
    have hc := congrArg (eval (fun _ : Fin 3 => x j+1)) he
    simp at hc

private theorem free_coordinate {P : Ideal (Trio k)} (hp : P.IsPrime) (h₂ : P.height ≤ 2)
    (x : Fin 3 → k) : ∃ i : Fin 3, X i-C (x i) ∉ P := by
  by_contra! h
  have step (j : Fin 3) :
      RingHom.ker (freeze x j.val) < RingHom.ker (freeze x (j.val+1)) := by
    apply freeze_lt x j
    intro i hi
    rw [RingHom.mem_ker,map_sub,freeze,eval₂Hom_X',if_pos (Nat.lt_succ_of_le hi),
      eval₂Hom_C,sub_self]
  haveI hh (n : ℕ) : (RingHom.ker (freeze x n)).IsPrime := RingHom.ker_isPrime _
  have ha : (RingHom.ker (freeze x 0)).height+1 ≤ (RingHom.ker (freeze x 1)).height :=
    Ideal.height_add_one_le_of_lt_of_isPrime (step 0)
  have hb : (RingHom.ker (freeze x 1)).height+1 ≤ (RingHom.ker (freeze x 2)).height :=
    Ideal.height_add_one_le_of_lt_of_isPrime (step 1)
  have hc : (RingHom.ker (freeze x 2)).height+1 ≤ P.height :=
    Ideal.height_add_one_le_of_lt_of_isPrime (freeze_lt x 2 (fun i _ => h i))
  have hh₁ : (1:ENat) ≤ (RingHom.ker (freeze x 1)).height :=
    le_trans (le_add_self) ha
  have h3 : (1:ENat)+1+1 ≤ 2 :=
    (add_le_add_left ((add_le_add_left hh₁ 1).trans hb) 1).trans (hc.trans h₂)
  norm_num at h3


variable {R : Type} [CommRing R] [Algebra k R] {α : Type*} {Λ : Finset α}

theorem Free.standard {W : Filtered k (MvPolynomial (Fin 3) k)}
    {φ : α → MvPolynomial (Fin 3) k →ₐ[k] k}
    (h : ∀ i, (X i : MvPolynomial (Fin 3) k) ∈ W.W 2) : Free W Λ φ := by
  intro P hp hd z hz
  obtain ⟨i,hi⟩ := free_coordinate hp hd (fun j => φ z (X j))
  have hc (c : k) : C c ∈ W.W 2 := by
    rw [show (C c : MvPolynomial (Fin 3) k) = c • (1 : MvPolynomial (Fin 3) k) by
      rw [smul_eq_C_mul,mul_one]]
    exact (W.W 2).smul_mem _ (W.mono (by decide : 0 ≤ 2) W.one)
  refine ⟨_,(W.W 2).sub_mem (h i) (hc _),?_,hi⟩
  rw [map_sub,show φ z (C (φ z (X i)))=φ z (X i) from (φ z).commutes _,sub_self]

local notation "A" => MvPolynomial (Fin 3) k

theorem Free.localized [Algebra A R] (d : A) [IsLocalization.Away d R]
    {W : Filtered k R} {φ : α → R →ₐ[k] k} [IsScalarTower k A R]
    (h : ∀ z∈Λ, ∀ i : Fin 3, ∃ c : R, IsUnit c ∧
      c*(algebraMap A R (X i)-algebraMap k R (φ z (algebraMap A R (X i)))) ∈ W.W 2) :
    Free W Λ φ := by
  intro P hp hd z hz
  have h₀ : (P.under A).height ≤ 2 := by
    rw [IsLocalization.height_under (Submonoid.powers d)]
    exact hd
  obtain ⟨i,hi⟩ := free_coordinate (P:=P.under A) (by infer_instance) h₀
    (fun j => φ z (algebraMap A R (X j)))
  obtain ⟨c,hc,hr⟩ := h z hz i
  refine ⟨_,hr,?_,?_⟩
  · simp [AlgHom.commutes]
  · intro hn
    have hn' := (hp.mem_or_mem hn).resolve_left (fun hu => hp.ne_top (Ideal.eq_top_of_isUnit_mem _ hu hc))
    apply hi
    change algebraMap A R (X i - algebraMap k A (φ z (algebraMap A R (X i)))) ∈ P
    rw [map_sub,←IsScalarTower.algebraMap_apply]
    exact hn'

end
end Aster71.Plane.Cubic
end
set_option maxHeartbeats 1850000
set_option maxRecDepth 12000
noncomputable section
namespace Aster71.Plane.Cubic
open Finset Module
open scoped Classical
variable {k R : Type} [Field k] [CommRing R] [Algebra k R]
  [IsDomain R] [IsNoetherianRing R] [UniqueFactorizationMonoid R]
  {α ι : Type*} {Γ : Finset α}
  {W : Filtered k R} {Λ : Finset α} {I : Finset ι} {φ : α → R →ₐ[k] k} {hit : ι → α → Prop}
  {C : ℕ}
private theorem low {P Q : Ideal R} {f : R} (hp : P.IsPrime) (hh : P.height ≤ 1)
    (hQ : Q ∈ (P ⊔ Ideal.span ({f} : Set R)).minimalPrimes) : Q.height ≤ 2 := by
  have hpri : P.IsPrincipal := by
    by_cases he : P = ⊥
    · subst P; infer_instance
    have h₀ := Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr he)
    rw [Ideal.height_bot,zero_add] at h₀
    exact UniqueFactorizationMonoid.isPrincipal_of_height_eq_one (le_antisymm hh h₀)
  obtain ⟨a,ha⟩ := hpri
  have he : P ⊔ Ideal.span ({f} : Set R) = Ideal.span ({a,f} : Set R) := by
    rw [ha,←Ideal.span_union]
    simp [Set.pair_comm]
  rw [he] at hQ
  have hf : ({a,f} : Set R).Finite := (Set.finite_singleton f).insert a
  have hc : ({a,f} : Set R).ncard ≤ 2 := by simpa using Set.ncard_insert_le a {f}
  exact (Ideal.height_le_ncard_of_mem_minimalPrimes_span hf hQ).trans (by exact_mod_cast hc)

private theorem rise {P : Ideal R} {d : ℕ}
    (hN : I.card ≤ 262144)
    (hA : ∀ z ∈ Λ, 178304 ≤ (I.filter fun i => hit i z).card)
    (hd : ∀ z ∈ Λ, ∀ w ∈ Λ, z ≠ w → (I.filter fun i => hit i z ∧ hit i w).card ≤ 132162)
    (ht : Tests W Λ I φ hit) (hf : Free W Λ φ)
    (hs : Γ ⊆ Λ) (hp : P.IsPrime) (hh : P.height ≤ 2)
    (ha : ∀ z∈Γ, P ≤ RingHom.ker (φ z))
    (next : ∀ f : R, ∀ Q ∈ (P ⊔ Ideal.span ({f} : Set R)).minimalPrimes, ∀ A ⊆ Γ,
      (∀ z∈A, Q ≤ RingHom.ker (φ z)) → Lower W Q A d C) :
    Lower W P Γ (d+1) ((d+1)*(194310*C)) := by
  by_cases h₁ : 1 < Γ.card
  · obtain ⟨b,f,T,hb,hf₁,hf₂,hT,hf₃,hcount⟩ := ht.cut hs ha hN hA hd h₁
    exact Lower.up hp (fun z hz => ha z (hT hz)) hf₁ hf₂ hf₃ hb hcount
      (fun Q hQ A hAT => next f Q hQ A (hAT.trans hT))
  by_cases h₀ : Γ=∅
  · exact Lower.empty h₀
  obtain ⟨z,hz⟩ := card_eq_one.mp (show Γ.card=1 by
    have hx := card_pos.mpr (nonempty_iff_ne_empty.mpr h₀)
    omega)
  obtain ⟨f,hf₁,hf₂,hf₃⟩ := hf P hp hh z (hs (by simp [hz]))
  have ha' (w : α) (hw : w∈Γ) : φ w f=0 := by
    have : w=z := by simpa [hz] using hw
    exact this.symm ▸ hf₂
  exact Lower.up hp ha hf₁ hf₃ ha' (by decide) (by omega) (next f)

private theorem middle {P : Ideal R}
    (hN : I.card ≤ 262144)
    (hA : ∀ z ∈ Λ, 178304 ≤ (I.filter fun i => hit i z).card)
    (hd : ∀ z ∈ Λ, ∀ w ∈ Λ, z ≠ w → (I.filter fun i => hit i z ∧ hit i w).card ≤ 132162)
    (hi : Set.InjOn φ ↑Λ) (ht : Tests W Λ I φ hit) (hf : Free W Λ φ)
    (hs : Γ ⊆ Λ) (hp : P.IsPrime) (hh : P.height ≤ 1)
    (ha : ∀ z∈Γ, P ≤ RingHom.ker (φ z)) :
    Lower W P Γ 2 (2*194310^2) := by
  refine rise (d:=1) (C:=1*(194310*1)) hN hA hd ht hf hs hp (hh.trans (by decide)) ha ?_
  intro f Q hQ B hB hb
  refine rise (d:=0) (C:=1) hN hA hd ht hf (hB.trans hs) hQ.1.1 (low hp hh hQ) hb ?_
  intro F J hJ A hA₀ hh'
  exact Lower.points hh' (hi.mono (fun _ hz => hs (hB (hA₀ hz))))

private theorem finish {r : ℕ} (hg : Growth W C)
    (h : Lower W ⊥ Λ 3 (6*r)) : Λ.card ≤ C*r := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨M,hM⟩ := hg
  apply cube_limit (c:=c+M)
  intro n
  calc
    Λ.card*n^3 ≤ 6*r*W.width ⊥ (n+c) := hc n
    _ = r*(6*W.width ⊥ (n+c)) := by ring
    _ ≤ r*(6*finrank k (W.W (n+c))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (W.width_le ..))
    _ ≤ r*(C*(n+c+M)^3) := Nat.mul_le_mul_left _ (hM _)
    _ = C*r*(n+(c+M))^3 := by ring

variable (W Λ I φ hit)

theorem project
    (hN : I.card ≤ 262144)
    (hA : ∀ z ∈ Λ, 178304 ≤ (I.filter fun i => hit i z).card)
    (hd : ∀ z ∈ Λ, ∀ w ∈ Λ, z ≠ w → (I.filter fun i => hit i z ∧ hit i w).card ≤ 132162)
    (hi : Set.InjOn φ ↑Λ) (ht : Tests W Λ I φ hit) (hf : Free W Λ φ) (hg : Growth W C) :
    Λ.card ≤ C*194310^3 := by
  apply finish hg
  refine rise (d:=2) (C:=2*194310^2) hN hA hd ht hf (Subset.refl _) (by infer_instance)
    (by rw [Ideal.height_bot]; exact bot_le) (fun _ _ => bot_le) ?_
  intro f Q hQ A hA' hq
  rw [bot_sup_eq] at hQ
  exact middle hN hA hd hi ht hf hA' hQ.1.1
    (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hQ) hq

theorem project_cut
    (hN : I.card ≤ 262144)
    (hA : ∀ z ∈ Λ, 178304 ≤ (I.filter fun i => hit i z).card)
    (hd : ∀ z ∈ Λ, ∀ w ∈ Λ, z ≠ w → (I.filter fun i => hit i z ∧ hit i w).card ≤ 132162)
    (hi : Set.InjOn φ ↑Λ) (ht : Tests W Λ I φ hit) (hf : Free W Λ φ) (hg : Growth W C)
    (F : R) (hF : F ≠ 0) {a : ℕ} (hmem : F∈W.W a) (ha : 0<a)
    (hz : ∀ z∈Λ, φ z F=0) :
    Λ.card ≤ C*a*194310^2 := by
  rw [mul_assoc C]
  apply finish hg
  rw [show 6*(a*194310^2)=3*(a*(2*194310^2)) by ring]
  refine Lower.up (d:=2) (P:=⊥) (r:=a) (by infer_instance) (fun _ _ => bot_le)
    hmem (by simpa using hF) hz ha (Nat.mul_comm _ _).le ?_
  intro Q hQ A hA' hq
  rw [bot_sup_eq] at hQ
  exact middle hN hA hd hi ht hf hA' hQ.1.1
    (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hQ) hq

end Aster71.Plane.Cubic
end
