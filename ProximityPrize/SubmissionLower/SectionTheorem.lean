import ProximityPrize.SubmissionLower.Sky008
/- Products of two-dimensional spaces control many sections in one step. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
noncomputable section
namespace Koala29.Sections
open Module Submodule Finset
open scoped Classical
variable {K R T ι : Type*} [Field K] [CommRing R] [IsDomain R] [Algebra K R]
variable [CommRing T] [Algebra K T]
variable {U V A B : Submodule K R} {s : Finset ι}

private theorem count_image (A : Submodule K R) [Module.Finite K A] (f : R →ₗ[K] T) :
    finrank K (A.map f) + finrank K (A ⊓ LinearMap.ker f : Submodule K R) = finrank K A := by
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

theorem step [Module.Finite K V] (g : R) (φ : R →ₐ[K] T)
    (hne : g ≠ 0) (h : φ g = 0) (f : U ≤ V) (j : ∀ x ∈ U, g*x ∈ V) :
    finrank K U + finrank K (U.map φ.toLinearMap) ≤ finrank K V := by
  have hu : U.map (LinearMap.mulLeft K g) ≤ V ⊓ LinearMap.ker φ.toLinearMap := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨j x hx,?_⟩
    change φ (g*x) = 0
    rw [map_mul,h,zero_mul]
  have hf : Function.Injective (LinearMap.mulLeft K g) := fun _ _ e => mul_left_cancel₀ hne e
  have hr := (U.equivMapOfInjective (LinearMap.mulLeft K g) hf).finrank_eq
  have hm := Submodule.finrank_mono hu
  have hl := Submodule.finrank_mono (Submodule.map_mono (f:=φ.toLinearMap) f)
  have hc := count_image V φ.toLinearMap
  omega

def two (K : Type*) [Field K] [Algebra K R] (x : R) : Submodule K R :=
  1 ⊔ span K {x}

theorem two_fin (x : R) : (two K x).FG :=
  (Submodule.fg_of_isUnit isUnit_one).sup (fg_span_singleton x)

theorem product (s : Finset ι) (g : ι → R) (φ : ι → R →ₐ[K] T)
    (hne : ∀ i ∈ s, g i ≠ 0) (h : ∀ i ∈ s, φ i (g i) = 0)
    [Module.Finite K U] :
    let M := (∏ i ∈ s, two K (g i)) * U
    U ≤ M ∧ M.FG ∧
      finrank K U + ∑ i ∈ s, finrank K (U.map (φ i).toLinearMap) ≤ finrank K M := by
  induction s using Finset.induction_on with
  | empty =>
    dsimp
    rw [one_mul]
    exact ⟨le_rfl,FG.of_finite,le_rfl⟩
  | @insert i s hi ih =>
    dsimp
    rw [prod_insert hi,sum_insert hi,mul_assoc]
    let N := (∏ j ∈ s, two K (g j))*U
    obtain ⟨hU,hN,hf⟩ := ih (fun j hj => hne j (mem_insert_of_mem hj))
      (fun j hj => h j (mem_insert_of_mem hj))
    have : Module.Finite K N := Module.Finite.iff_fg.mpr hN
    have hg : (two K (g i)*N).FG := (two_fin _).mul hN
    have : Module.Finite K ↥(two K (g i)*N) := Module.Finite.iff_fg.mpr hg
    have he : N ≤ two K (g i)*N := by
      intro x hx
      have hm : (1:R) ∈ two K (g i) := Submodule.one_le.mp le_sup_left
      simpa only [one_mul] using Submodule.mul_mem_mul hm hx
    have hin : span K {g i} ≤ two K (g i) := le_sup_right
    have hp : ∀ x ∈ N, g i * x ∈ two K (g i)*N :=
      fun x hx => Submodule.mul_mem_mul (hin (mem_span_singleton_self _)) hx
    refine ⟨hU.trans he,hg,?_⟩
    rw [add_left_comm,add_comm]
    exact (Nat.add_le_add hf (Submodule.finrank_mono
      (Submodule.map_mono (f:=(φ i).toLinearMap) hU))).trans
        (step (g i) (φ i) (hne i (mem_insert_self ..)) (h i (mem_insert_self ..)) he hp)

end Koala29.Sections
namespace Koala29.Sections
open Module Submodule Finset Atlas71
open scoped Classical
variable {K R T ι : Type*} [Field K] [CommRing R] [IsDomain R] [Algebra K R]
variable [CommRing T] [Algebra K T]
variable {U V A B : Submodule K R} {s : Finset ι}

theorem increments (φ : ι → R →ₐ[K] T) (g : ι → R) (m : ℕ)
    (hne : ∀ i ∈ s, g i ≠ 0) (h : ∀ i ∈ s, φ i (g i) = 0)
    [Module.Finite K U] :
    let M := (∏ i ∈ s, two K (g i))^m * U
    U ≤ M ∧ M.FG ∧
      finrank K U + m * ∑ i ∈ s, finrank K (U.map (φ i).toLinearMap) ≤ finrank K M := by
  induction m with
  | zero =>
    dsimp
    rw [pow_zero,one_mul,zero_mul,add_zero]
    exact ⟨le_rfl,FG.of_finite,le_rfl⟩
  | succ m ih =>
    dsimp
    rw [pow_succ',mul_assoc,Nat.succ_mul,← add_assoc]
    let N := (∏ i ∈ s, two K (g i))^m * U
    obtain ⟨hu,hN,hg⟩ := ih
    have : Module.Finite K N := Module.Finite.iff_fg.mpr hN
    obtain ⟨hl,hf,hr⟩ := product s g φ (U:=N) hne h
    refine ⟨hu.trans hl,hf,(Nat.add_le_add hg ?_).trans hr⟩
    exact Finset.sum_le_sum fun i _ => Submodule.finrank_mono
      (Submodule.map_mono (f:=(φ i).toLinearMap) hu)

theorem leading_jump (f : Table) (n D k t : ℕ)
    (hf : ∀ i j, k ≤ i → k ≤ j → delta 1 n f i j = D) :
    Coeff (fun j => f (k+t) j - f k j) n (t * (D:ℤ)) := by
  have eqn (m j : ℕ) :
      diff^[m] (fun j => f (k+t) j - f k j) j = delta 0 m f (k+t) j - delta 0 m f k j := by
    induction m generalizing j with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply',diff,ih,ih,delta_zero_succ]
      simp only [Atlas71.col]
      omega
  refine ⟨k,fun j hj => (eqn n j).trans ?_⟩
  clear eqn
  induction t with
  | zero => simp
  | succ t ih =>
    have h := hf (k+t) j (by omega) hj
    rw [delta_succ,row] at h
    rw [show k+t.succ=k+t+1 by omega,Nat.cast_succ,add_mul,one_mul]
    omega

def series (A B : Submodule K R) : Table :=
  fun i j => finrank K ↥(A^i * B^j)

theorem section_estimate [Module.Finite K A] [Module.Finite K B]
    (φ : ι → R →ₐ[K] T) (g : ι → R) (a b n D k : ℕ)
    (hne : ∀ i ∈ s, g i ≠ 0) (h : ∀ i ∈ s, φ i (g i) = 0)
    (hA : (1:R) ∈ A) (hab : (∏ i ∈ s, two K (g i))^a ≤ A^b)
    (hF : ∀ i j, k ≤ i → k ≤ j → delta 1 n (series A B) i j = D)
    (w : ι → ℕ)
    (pad : ∀ j, ∀ i ∈ s, w i * j^n ≤ finrank K ((B^j : Submodule K R).map (φ i).toLinearMap)) :
    n.factorial * (a * ∑ i ∈ s, w i) ≤ b * D := by
  have hh := leading_jump _ _ _ _ b hF
  have hh' := general_monomial (a * ∑ i ∈ s, w i) n
  suffices hcomp : ∀ j : ℕ, ((a * ∑ i ∈ s, w i : ℕ) : ℤ) * j^n ≤
      series A B (k+b) j - series A B k j by
    exact_mod_cast hh'.compare hh ⟨0,fun j _ => hcomp j⟩
  intro j
  let U := A^k * B^j
  have hA' : A.FG := FG.of_finite
  have hB' : B.FG := FG.of_finite
  have : Module.Finite K U := Module.Finite.iff_fg.mpr ((hA'.pow k).mul (hB'.pow j))
  have : Module.Finite K ↥(A^(k+b)*B^j) :=
    Module.Finite.iff_fg.mpr ((hA'.pow (k+b)).mul (hB'.pow j))
  have ha : (1:R) ∈ A^k := by
    simpa only [one_pow] using A.pow_mem_pow hA k
  have he : B^j ≤ U := by
    intro x hx
    simpa only [one_mul] using Submodule.mul_mem_mul ha hx
  have hp : (∏ i ∈ s, two K (g i))^a * U ≤ A^(k+b)*B^j := by
    rw [Nat.add_comm k,pow_add,mul_assoc]
    exact Submodule.mul_le.mpr fun _ hx _ hy => Submodule.mul_mem_mul (hab hx) hy
  have hw : (∑ i ∈ s, w i)*j^n ≤ ∑ i ∈ s, finrank K (U.map (φ i).toLinearMap) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => (pad j i hi).trans
      (Submodule.finrank_mono (Submodule.map_mono (f:=(φ i).toLinearMap) he))
  have hv := (increments φ g a (U:=U) hne h).2.2.trans (Submodule.finrank_mono hp)
  have hq := (Nat.add_le_add_left (Nat.mul_le_mul_left a hw) (finrank K U)).trans hv
  rw [← Nat.mul_assoc,Nat.add_comm] at hq
  unfold series
  apply le_sub_iff_add_le.mpr
  exact_mod_cast hq

end Koala29.Sections
namespace Koala29.Sections
open Module Finset MvPolynomial Atlas71
open scoped Classical
universe uK
variable {σ τ K L : Type uK} {ι : Type*} [Field K] [Field L] [Algebra K L]
variable [Fintype τ]
variable {B V : Submodule K (MvPolynomial σ K)}
variable (ord : MonomialOrder τ) (ψ : MvPolynomial τ K →ₐ[K] L)

/-- A coordinate section retains the squarefree padding in all remaining variables. -/
theorem in_section (E : τ ↪ σ) (φ : MvPolynomial σ K →ₐ[K] MvPolynomial τ K)
    (h : ∀ j : τ, φ («X» (E j)) = «X» j) (hv : enlarge V ≤ B) :
    enlarge (V.map φ.toLinearMap) ≤ B.map φ.toLinearMap := by
  have hs : φ.comp (rename E) = AlgHom.id _ _ := by
    ext j
    simp [h]
  apply enlarge_le
  rintro _ ⟨p,hp,rfl⟩ e he
  have he' (j : σ) : (e.embDomain E) j ≤ 1 := by
    by_cases hj : j ∈ Set.range E
    · obtain ⟨u,rfl⟩ := hj
      rw [Finsupp.embDomain_apply_self]; exact he u
    · rw [Finsupp.embDomain_of_notMem_range _ _ _ hj]; exact Nat.zero_le _
  refine ⟨_,hv (enlarged hp he'),?_⟩
  change φ (p * monomial (e.embDomain E) 1) = φ p * monomial e 1
  rw [map_mul,Finsupp.embDomain_eq_mapDomain,← rename_monomial]
  exact congrArg (fun f => φ p * f) (DFunLike.congr_fun hs (monomial e 1))

include ord ψ in
theorem padded_sections [Module.Finite K V] [Module.Finite K B]
    (hi : Function.Injective ψ) (E : τ ↪ σ)
    (φ : MvPolynomial σ K →ₐ[K] MvPolynomial τ K)
    (h : ∀ j : τ, φ («X» (E j)) = «X» j) (hv : enlarge V ≤ B) (q : ℕ) :
    finrank K (V.map φ.toLinearMap) * q ^ Fintype.card τ ≤
      finrank K ((B ^ q : Submodule K (MvPolynomial σ K)).map φ.toLinearMap) := by
  rw [Submodule.map_pow,← map_rank hi]
  refine rank_padding ord hi (one_ne_zero : (1:L) ≠ 0) _ ?_ q
  intro p hp e he
  rw [one_mul]
  exact Submodule.mem_map_of_mem (in_section E φ h hv (enlarged hp he))

include ord ψ in
theorem motion_sections {s : Finset ι}
    {A : Submodule K (MvPolynomial σ K)} [Module.Finite K A] [Module.Finite K B]
    [Module.Finite K V] {d : ℕ → ℕ} {a b : ℕ}
    (hi : Function.Injective ψ) (E : ι → τ ↪ σ)
    (φ : ι → MvPolynomial σ K →ₐ[K] MvPolynomial τ K)
    (h : ∀ i ∈ s, ∀ j : τ, φ i («X» (E i j)) = «X» j) (hv : enlarge V ≤ B)
    (g : ι → MvPolynomial σ K) (hne : ∀ i ∈ s, g i ≠ 0)
    (hz : ∀ i ∈ s, φ i (g i) = 0)
    (hA : (1:MvPolynomial σ K) ∈ A) (hab : (∏ i ∈ s, two K (g i))^a ≤ A^b)
    (hm : Atlas71.Multi.Motion A B ⊥ (Fintype.card τ + 1) d) :
    (Fintype.card τ).factorial * (a * ∑ i ∈ s, finrank K (V.map (φ i).toLinearMap)) ≤
      b * d (Fintype.card τ) := by
  obtain ⟨k,hk⟩ := hm 1 (Fintype.card τ) (Nat.add_comm ..)
  have he : Atlas71.Multi.ranks A B ⊥ = series A B := by
    funext i j
    rw [Atlas71.Multi.ranks,Atlas71.Multi.col_bot]
    rfl
  rw [he] at hk
  exact section_estimate φ g a b _ _ k hne hz hA hab hk _
    (fun j i h' => padded_sections ord ψ hi (E i) (φ i) (h i h') hv j)
end Koala29.Sections

end
