import ProximityPrize.SubmissionLower.QuadFreezeBudget
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.IsIntegral
import ProximityPrize.SubmissionLower.QuadLoomImage
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring
import ProximityPrize.SubmissionLower.QuadFreezeExact
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.CharP.Basic
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Plane.Cramer.Circle
open MvPolynomial Finset
open scoped Classical
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12500
private theorem minimal_pick {R ι I J : Type} [CommRing R] [IsDomain R] [Fintype I] [Fintype J]
    (Γ : Finset ι) (e : ι → (I → R) →ₗ[R] R)
    (M : (J → R) →ₗ[R] (I → R)) (hm : Function.Injective M)
    (hk : ∀ z∈Γ,∀ f,e z (M f)=0) :
    ∃ Δ⊆Γ, Δ.card + Fintype.card J ≤ Fintype.card I ∧
    ∀ f : I → R, (∀ z∈Δ,e z f=0) → ∀ z∈Γ,e z f=0 := by
  let ok (s : Finset ι) := ∀ f : I → R, (∀ z∈s,e z f=0) → ∀ z∈Γ,e z f=0
  let W := Γ.powerset.filter ok
  have hw : Γ∈W := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), fun _ h => h⟩
  obtain ⟨Δ,hΔ,hmin⟩ := exists_min_image W Finset.card ⟨_,hw⟩
  obtain ⟨hd,ha⟩ := mem_filter.mp hΔ
  have hs := mem_powerset.mp hd
  refine ⟨Δ,hs,?_,ha⟩
  have sep (i : Δ) : ∃ x : I → R, e i x ≠ 0 ∧ ∀ j : Δ, j≠i → e j x = 0 := by
    have he : ¬ok (Δ.erase i) := by
      intro h
      exact (card_erase_lt_of_mem i.property).not_ge
        (hmin _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans hs), h⟩))
    unfold ok at he
    push Not at he
    obtain ⟨x,hx,z,hz,hn⟩ := he
    refine ⟨x,?_,fun j hj => hx j (mem_erase.mpr ⟨fun h => hj (Subtype.ext h),j.property⟩)⟩
    intro hi
    refine hn (ha x ?_ z hz)
    intro b hb
    by_cases h : b = i
    · exact h.symm ▸ hi
    exact hx b (mem_erase.mpr ⟨h,hb⟩)
  choose x hx he using sep
  let B := Pi.basisFun R J
  let v : (↥Δ ⊕ J) → I → R := Sum.elim x (fun j => M (B j))
  have hli : LinearIndependent R v := by
    apply Fintype.linearIndependent_iff.mpr
    intro d h
    rw [Fintype.sum_sum_type] at h
    change (∑ i : Δ, d (.inl i) • x i) + (∑ j : J, d (.inr j) • M (B j)) = 0 at h
    have hl (i : Δ) : d (.inl i) = 0 := by
      have ho := congrArg (e i) h
      simp only [map_add,map_zero,map_sum,map_smul,hk _ (hs i.property),smul_zero,
        sum_const_zero,add_zero] at ho
      rw [Fintype.sum_eq_single i] at ho
      · exact (mul_eq_zero.mp (show d (.inl i) * e i (x i) = 0 from ho)).resolve_right (hx i)
      intro j hj
      rw [he j i (Ne.symm hj),smul_zero]
    simp only [hl,zero_smul,sum_const_zero,zero_add,← map_smul,← map_sum] at h
    have hz : (∑ j : J,d (.inr j) • B j) = 0 := hm (h.trans (map_zero M).symm)
    have hr := Fintype.linearIndependent_iff.mp B.linearIndependent (fun j => d (.inr j)) hz
    exact Sum.rec hl hr
  simpa only [Fintype.card_sum,Fintype.card_coe,Module.finrank_pi] using hli.fintype_card_le_finrank

theorem rows_pick_core {k ι : Type} [Field k] (Γ:Finset ι) (g:ι→Polynomial k) (S T:ι→k)
    (F:Poly k) (δ D B L:ℕ)
    (hpack : ∃ H : (Col (D-δ) (B-2) (L-1)→Polynomial k) →ₗ[Polynomial k]
        (Col D B L→Polynomial k), Function.Injective H ∧ ∀ f, pack (H f) = F * pack f)
    (hv:∀ z∈Γ,eval ![g z,(g z).derivative,Polynomial.C (S z),Polynomial.C (T z)] F=0) :
    ∃ Δ⊆Γ, Δ.card + Fintype.card (Col (D-δ) (B-2) (L-1)) ≤ Fintype.card (Col D B L) ∧
      ∀ f:Col D B L→Polynomial k,
      (∀ z∈Δ,eval ![g z,(g z).derivative,Polynomial.C (S z),Polynomial.C (T z)] (pack f)=0) →
      ∀ z∈Γ,eval ![g z,(g z).derivative,Polynomial.C (S z),Polynomial.C (T z)] (pack f)=0 := by
  obtain ⟨M,hm,hp⟩ := hpack
  let v (z : ι) := ![g z,(g z).derivative,Polynomial.C (S z),Polynomial.C (T z)]
  let e (z : ι) : (Col D B L → Polynomial k) →ₗ[Polynomial k] Polynomial k :=
    { toFun := fun f => eval (v z) (pack f)
      map_add' := by
        intro f h
        simp only [pack,Pi.add_apply,map_add,add_mul,sum_add_distrib]
      map_smul' := by
        intro r f
        simp only [pack,Pi.smul_apply,smul_eq_mul,map_mul,mul_assoc,← mul_sum,eval_C,
          RingHom.id_apply] }
  refine minimal_pick Γ e M hm ?_
  intro z hz f
  change eval (v z) (pack (M f))=0
  rw [hp,map_mul,show eval (v z) F=0 from hv z hz,zero_mul]

variable {k : Type} [Field k] {D B L : ℕ}
open scoped Pointwise in
theorem mul_pack (F:Poly k) (δ D B L:ℕ)
    (hd:δ≤D) (hb:2≤B) (hl:1≤L) (hf:F≠0)
    (hw:∀ u∈F.support,u 0+u 1≤δ ∧ u 1≤2 ∧ u 2≤1 ∧ u 3≤1) :
    ∃ H : (Col (D-δ) (B-2) (L-1)→Polynomial k) →ₗ[Polynomial k] (Col D B L→Polynomial k),
         Function.Injective H ∧ ∀ f, pack (H f) = F * pack f := by
  let H (f : Col (D-δ) (B-2) (L-1)→Polynomial k) (e : Col D B L) :=
    (F * pack f).coeff (key e)
  have E (f : Col (D-δ) (B-2) (L-1)→Polynomial k) : pack (H f) = F * pack f := by
    apply unpack_eq
    intro u hu
    obtain ⟨a,ha,b,hb',rfl⟩ := Finset.mem_add.mp (support_mul _ _ hu)
    have h₁ := hw a ha
    have h₂ := pack_support f b hb'
    simp only [Finsupp.add_apply]
    omega
  let A : (Col (D-δ) (B-2) (L-1)→Polynomial k) →ₗ[Polynomial k] (Col D B L→Polynomial k) :=
    { toFun := H
      map_add' := by
        intro f g
        apply pack_inj
        rw [pack_add,E,E,E,pack_add,mul_add]
      map_smul' := by
        intro a f
        change H (a • f) = a • H f
        apply pack_inj
        rw [pack_smul,E,E,pack_smul,mul_left_comm] }
  refine ⟨A,?_,E⟩
  intro f g h
  apply pack_inj
  apply mul_left_cancel₀ hf
  change H f = H g at h
  rw [← E,← E,h]

theorem divide_size {F G : Poly k} {δ : ℕ} (hf : F ≠ 0)
    (hδ : weightedTotalDegree total F=δ)
    (hV : degreeOf 1 F=2) (hS : degreeOf 2 F=1) (hT : degreeOf 3 F=1)
    (hp : ∀ u∈(F*G).support,u 0+u 1≤D ∧ u 1≤B ∧ u 2≤L ∧ u 3≤L) :
    ∀ u∈G.support,u 0+u 1≤D-δ ∧ u 1≤B-2 ∧ u 2≤L-1 ∧ u 3≤L-1 := by
  by_cases hg : G = 0
  · simp [hg]
  rw [size_iff] at hp ⊢
  rw [weight_mul _ hf hg,degreeOf_mul_eq hf hg,degreeOf_mul_eq hf hg,
    degreeOf_mul_eq hf hg,hδ,hV,hS,hT] at hp
  omega

open MvPolynomial Finset
open scoped Classical

theorem rows_pick {k ι : Type} [Field k] (Γ:Finset ι) (g:ι→Polynomial k) (S T:ι→k)
    (F:Poly k) (δ D B L:ℕ) (hd:δ≤D) (hb:2≤B) (hl:1≤L) (hf:F≠0)
    (hw:∀ u∈F.support,u 0+u 1≤δ ∧ u 1≤2 ∧ u 2≤1 ∧ u 3≤1)
    (hv:∀ z∈Γ,eval ![g z,(g z).derivative,Polynomial.C (S z),Polynomial.C (T z)] F=0) :
    ∃ Δ⊆Γ, Δ.card + Fintype.card (Col (D-δ) (B-2) (L-1)) ≤ Fintype.card (Col D B L) ∧
      ∀ f:Col D B L→Polynomial k,
      (∀ z∈Δ,eval ![g z,(g z).derivative,Polynomial.C (S z),Polynomial.C (T z)] (pack f)=0) →
      ∀ z∈Γ,eval ![g z,(g z).derivative,Polynomial.C (S z),Polynomial.C (T z)] (pack f)=0 :=
  rows_pick_core Γ g S T F δ D B L (mul_pack F δ D B L hd hb hl hf hw) hv

end
section
variable {k : Type} [Field k] {D B L : ℕ}
open Module
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
section
variable {κ ι : Type}
set_option maxHeartbeats 1250000
set_option maxRecDepth 12500
private theorem step_lower (J : Finset κ) (site : κ → k)
    (hs : Set.InjOn site ↑J) (n : κ → ℕ) {P : Polynomial k} (hP : P ≠ 0)
    (h : ∀ i ∈ J, (px-pc (site i))^(n i) ∣ P) : (∑ i∈J,n i) ≤ P.natDegree := by
  have hv : (∏ i ∈ J, (px-pc (site i))^(n i)) ∣ P := by
    apply Finset.prod_dvd_of_coprime _ h
    intro i hi j hj hne
    have hu := Polynomial.pairwise_coprime_X_sub_C (Function.injective_id (α:=k))
      (show site i ≠ site j from fun e => hne (hs hi hj e))
    exact hu.pow
  have hh := Polynomial.natDegree_le_of_dvd hv hP
  rw [Polynomial.natDegree_prod _ _ (fun i _ =>
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))] at hh
  simpa [Polynomial.natDegree_pow,Nat.mul_comm] using hh

/-- Retain only the coefficients from degree m up. Any nonzero polynomial
in a coordinate of the given subspace has a nonzero leading coefficient there. -/
private theorem step_band {Δ : Finset ι} (U : Submodule k (↥Δ → Polynomial k))
    (R m : ℕ) (h : ∀ f ∈ U, ∀ z, f z ≠ 0 → m ≤ (f z).natDegree ∧ (f z).natDegree ≤ R) :
    finrank k U ≤ Δ.card*(R+1-m) := by
  let T : U →ₗ[k] ((↥Δ × Fin (R+1-m)) → k) :=
    { toFun := fun f i => (f.val i.1).coeff (m + i.2.val)
      map_add' := by
        intro f g
        funext i
        simp [Polynomial.coeff_add]
      map_smul' := by
        intro c f
        funext i
        simp [Polynomial.coeff_smul] }
  have hi : Function.Injective T := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    apply Subtype.ext
    funext z
    change f.val z = 0
    by_contra hn
    obtain ⟨hl,hu⟩ := h f.val f.property z hn
    let i : Fin (R+1-m) := ⟨(f.val z).natDegree-m,by omega⟩
    have he := congrFun hf (z,i)
    change (f.val z).coeff (m+((f.val z).natDegree-m)) = 0 at he
    rw [Nat.add_sub_of_le hl] at he
    exact Polynomial.leadingCoeff_ne_zero.mpr hn he
  simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_coe] using LinearMap.finrank_le_finrank_of_injective hi

theorem step_image (Δ : Finset ι) (g : ι→Polynomial k) (S T : ι→k) (I : Finset κ)
    (site value : κ→k) (D B L N A R : ℕ) (n : κ → ℕ) (hs : Set.InjOn site ↑I)
    (hdeg : ∀ z∈Δ,(g z).natDegree ≤ N)
    (hit : ∀ z∈Δ, A ≤ ∑ i∈I.filter (fun i => (g z).eval (site i)=value i),n i)
    (ha : A ≤ R) (U : Submodule k (Col D B L→Polynomial k)) [Module.Finite k U]
    (hu : ∀ f∈U, (∀ e,(f e).natDegree+N*(e.val.1.1+e.val.1.2) ≤ R) ∧
      ∀ i∈I, C (px-pc (site i)) ^ (n i) ∣ tube (site i) (value i) (pack f)) :
    ∃ E : U →ₗ[k] (↥Δ→Polynomial k),
      (∀ f z, E f z = eval ![g z.val,(g z.val).derivative,pc (S z.val),pc (T z.val)] (pack f.val)) ∧
      finrank k (LinearMap.range E) ≤ Δ.card * (R+1-A) := by
  let E : U →ₗ[k] (↥Δ → Polynomial k) :=
    { toFun := fun f z => read (g z.val) (S z.val) (T z.val) f.val
      map_add' := by
        intro f g
        funext z
        exact read_add _ _ _ _ _
      map_smul' := by
        intro c f
        funext z
        exact read_smul _ _ _ c _ }
  refine ⟨E,fun f z => rfl,step_band _ _ _ ?_⟩
  rintro _ ⟨f,rfl⟩ z hn
  obtain ⟨hf,hc⟩ := hu f.val f.property
  refine ⟨?_,read_degree _ _ _ _ (hdeg z.val z.property) hf⟩
  refine (hit z.val z.property).trans
    (step_lower _ site (hs.mono (filter_subset _ _)) n hn ?_)
  intro i hi
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  exact tube_eval (S z.val) (T z.val) he (hc i hi)


private theorem step_via {M M' V : Type} [AddCommGroup M] [AddCommGroup M']
    [AddCommGroup V] [Module k M] [Module k M'] [Module k V]
    {U : Submodule k M} {U' : Submodule k M'} [Module.Finite k U']
    (E : U →ₗ[k] V) (J : M' →ₗ[k] M)
    (h : ∀ f:U, E f = 0 → ∃ g∈U', J g = f.val) :
    finrank k (LinearMap.ker E) ≤ finrank k U' := by
  let W := J.comp U'.subtype
  let T := U.subtype.comp (LinearMap.ker E).subtype
  have hi : Function.Injective T := Subtype.val_injective.comp Subtype.val_injective
  have he : LinearMap.range T ≤ LinearMap.range W := by
    rintro _ ⟨f,rfl⟩
    obtain ⟨g,hg,e⟩ := h f.val (LinearMap.mem_ker.mp f.property)
    exact ⟨⟨g,hg⟩,e⟩
  exact (LinearMap.finrank_range_of_inj hi).symm.le.trans
    ((Submodule.finrank_mono he).trans (LinearMap.finrank_range_le W))

theorem step_kernel {V : Type} [AddCommGroup V] [Module k V]
    {I : Finset κ} {site value : κ→k} {μ : κ→ℕ}
    {δ N R : ℕ} {n : κ → ℕ} {F : Poly k}
    (hd:δ≤D) (hb:2≤B) (hl:1≤L) (hf:F≠0)
    (hδ : weightedTotalDegree total F=δ)
    (hV : degreeOf 1 F=2) (hS : degreeOf 2 F=1) (hT : degreeOf 3 F=1)
    (hμ : ∀ i∈I, ¬C (px-pc (site i))^(μ i+1) ∣ tube (site i) (value i) F)
    (hr : N*D+altitude N F ≤ R)
    {U : Submodule k (Col D B L→Polynomial k)}
    {U' : Submodule k (Col (D-δ) (B-2) (L-1)→Polynomial k)} [Module.Finite k U']
    (hu : ∀ f∈U, (∀ e, (f e).natDegree + N*(e.val.1.1+e.val.1.2) ≤ R) ∧
          ∀ i∈I,C (px-pc (site i))^(n i) ∣ tube (site i) (value i) (pack f))
    (hu' : ∀ f, f ∈ U' ↔ (∀ e,(f e).natDegree + N*(e.val.1.1+e.val.1.2) ≤ R-altitude N F) ∧
          ∀ i∈I,C (px-pc (site i))^(n i-μ i) ∣ tube (site i) (value i) (pack f))
    (E : U →ₗ[k] V) (hv : ∀ f:U, E f = 0 → F ∣ pack f.val) :
    finrank k (LinearMap.ker E) ≤ finrank k U' := by
  have hw := (size_iff F δ 2 1).mpr ⟨hδ.le,hV.le,hS.le,hT.le⟩
  obtain ⟨H,_,hH⟩ := mul_pack F δ D B L hd hb hl hf hw
  apply step_via E (H.restrictScalars k)
  intro f he
  obtain ⟨G,hg⟩ := hv f he
  have hs := pack_support f.val
  rw [hg] at hs
  have eq := unpack_eq G (divide_size hf hδ hV hS hT hs)
  refine ⟨fun e => G.coeff (key e),?_,?_⟩
  · have hh := hu f.val f.property
    apply (hu' _).mpr
    constructor
    · have hx := (altitude_pack f.val N R (by omega)).mpr hh.1
      rw [hg] at hx
      rw [← altitude_pack,eq]
      · exact divide_height _ _ hf hx
      · exact (Nat.mul_le_mul_left N (Nat.sub_le _ _)).trans (by omega)
    · intro i hi
      rw [eq]
      apply divide_tube _ _ _ _ (hμ i hi)
      rw [← hg]
      exact hh.2 i hi
  · apply pack_inj
    change pack (H _) = pack f.val
    rw [hH,eq,hg]



end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12500
private theorem step_arith {C K u v W «Z» P Q R H r t : ℕ} (hc : r+K ≤ C)
    (hh : H ≤ R) (ht : t ≤ R)
    (hu : u+W+P=C*(R+1)) (hv : v+«Z»+Q=K*(R-H+1))
    (he : u ≤ r*(R+1-t)+v) :
    H*K+«Z»+t*(C-K)+Q ≤ W+P := by
  have hmul := Nat.mul_le_mul_right (R+1-t) (show r ≤ C-K by omega)
  have h₁ := congrArg (fun x => (C-K)*x) (show R+1-t+t=R+1 by omega)
  have h₂ := congrArg (fun x => K*x) (show R-H+1+H=R+1 by omega)
  have h₃ := congrArg (fun x => x*(R+1)) (show C-K+K=C by omega)
  rw [mul_add _ _ t,mul_comm _ t] at h₁
  rw [mul_add _ _ H,mul_comm _ H] at h₂
  rw [add_mul] at h₃
  omega

theorem step_charge {ι κ : Type} (Γ : Finset ι) (g : ι→Polynomial k) (S T : ι→k)
    (F : Poly k) (δ D B L : ℕ) (I : Finset κ) (site value : κ→k) (μ : κ→ℕ)
    (N A M : ℕ) (n : κ → ℕ) (hm : ∀ i∈I,n i≤M) (hd : δ≤D) (hb : 2≤B) (hl : 1≤L) (hf : F≠0)
    (hδ : weightedTotalDegree total F=δ)
    (hV : degreeOf 1 F=2) (hS : degreeOf 2 F=1) (hT : degreeOf 3 F=1)
    (hμ : ∀ i∈I, ¬C (px-pc (site i))^(μ i+1) ∣ tube (site i) (value i) F)
    (hs : Set.InjOn site ↑I) (hdeg : ∀ z∈Γ,(g z).natDegree ≤ N)
    (hit : ∀ z∈Γ, A ≤ ∑ i∈I.filter (fun i => (g z).eval (site i)=value i),n i)
    (hv : ∀ z∈Γ,eval ![g z,(g z).derivative,pc (S z),pc (T z)] F=0)
    (hvan : ∀ G : Poly k, (∀ u∈G.support,u 0+u 1≤D ∧ u 1≤B ∧ u 2≤L ∧ u 3≤L) →
      (∀ z∈Γ,eval ![g z,(g z).derivative,pc (S z),pc (T z)] G=0) → F ∣ G) :
    altitude N F * Fintype.card (Col (D-δ) (B-2) (L-1)) +
      N * (∑ e : Col (D-δ) (B-2) (L-1), (e.val.1.1 + e.val.1.2)) +
      A * (Fintype.card (Col D B L)-Fintype.card (Col (D-δ) (B-2) (L-1))) +
      (∑ i∈I,∑ e : Col (D-δ) (B-2) (L-1), (n i-μ i-wt (B-2) e.val)) ≤
      N * (∑ e : Col D B L, (e.val.1.1 + e.val.1.2)) +
      (∑ i∈I, ∑ e : Col D B L, (n i-wt B e.val)) := by
  let R := N*D+altitude N F+I.card*M+A
  have hD : N*(D-δ) ≤ N*D := Nat.mul_le_mul_left N (Nat.sub_le D δ)
  obtain ⟨U,hU,hu,du⟩ := sections I site value hs D B L N M R n hm (by unfold R; omega)
  obtain ⟨U',hU',hu',du'⟩ := sections I site value hs (D-δ) (B-2) (L-1) N M
    (R-altitude N F) (fun i => n i-μ i)
    (fun i hi => (Nat.sub_le _ _).trans (hm i hi)) (by unfold R; omega)
  letI : Module.Finite k U := hU
  letI : Module.Finite k U' := hU'
  have hw := (size_iff F δ 2 1).mpr ⟨hδ.le,hV.le,hS.le,hT.le⟩
  obtain ⟨Δ,hΔ,hc,hdet⟩ := rows_pick Γ g S T F δ D B L hd hb hl hf hw hv
  obtain ⟨E,hE,himage⟩ := step_image Δ g S T I site value D B L N A R n hs
    (fun z hz => hdeg z (hΔ hz)) (fun z hz => hit z (hΔ hz))
    (by unfold R; omega) U (fun f => (hu f).mp)
  have hker := step_kernel (n:=n) hd hb hl hf hδ hV hS hT hμ (show N*D+altitude N F ≤ R by
    unfold R; omega) (fun f => (hu f).mp) hu' E (by
      intro f he
      apply hvan _ (pack_support _)
      apply hdet
      intro z hz
      exact (hE f ⟨z,hz⟩).symm.trans (congrFun he ⟨z,hz⟩))
  apply step_arith hc (by unfold R; omega) (by unfold R; omega) du du'
  rw [← LinearMap.finrank_range_add_finrank_ker E]
  exact Nat.add_le_add himage hker


end
end
end Aster71.Plane.Cramer.Circle
end
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc
section
open Ideal Polynomial
variable {k : Type} [Field k] {n : ℕ}
set_option maxHeartbeats 440000
set_option maxRecDepth 12000
theorem height_at_max (M : Ideal (MvPolynomial (Fin n) k)) [M.IsMaximal] :
    (n:ℕ∞) ≤ M.height := by
  induction n with
  | zero => simp
  | succ n ih =>
    let A := MvPolynomial (Fin n) k
    let e := (MvPolynomial.finSuccEquiv k n).toRingEquiv
    let N := M.map e
    let p := N.under A
    haveI : N.IsMaximal := map_isMaximal_of_equiv e
    haveI : p.IsMaximal := Polynomial.isMaximal_comap_C_of_isJacobsonRing N
    have h := Polynomial.height_eq_height_add_one p N
    rw [←e.height_map M,show M.map e=N from rfl,h,Nat.cast_succ]
    exact add_le_add_left (ih p) _

private theorem rise_integral {A B D E : Type} [CommRing A] [CommRing B] [CommRing D] [CommRing E]
    (r : A →+* B) (hr : r.IsIntegral) (e : B ≃+* D)
    (f : E →+* A ⧸ RingHom.ker r) (hi : Function.Injective f) (hfi : f.IsIntegral) :
    ∃ g : E →+* D, Function.Injective g ∧ g.IsIntegral := by
  let g := e.toRingHom.comp r.kerLift
  have hg : g.IsIntegral := RingHom.IsIntegral.trans r.kerLift e.toRingHom hr.kerLift
      (RingHom.isIntegral_of_surjective _ e.surjective)
  exact ⟨g.comp f,(e.injective.comp (RingHom.kerLift_injective r)).comp hi,
      RingHom.IsIntegral.trans f g hfi hg⟩

private theorem lower (P : Ideal (MvPolynomial (Fin n) k)) [P.IsPrime] :
    ∃ s : ℕ, (n:ℕ∞) ≤ P.height+s ∧ ∃ f : MvPolynomial (Fin s) k →+*
      (MvPolynomial (Fin n) k ⧸ P), Function.Injective f ∧ f.IsIntegral := by
  induction n with
  | zero =>
    obtain ⟨s,_,f,hf,hfi⟩ := exists_integral_inj_algHom_of_quotient P IsPrime.ne_top'
    exact ⟨s,by simp,f.toRingHom,hf,hfi⟩
  | succ n ih =>
    by_cases he : P=⊥
    · have h := (Ideal.Quotient.mk_bijective_iff_eq_bot P).mpr he
      exact ⟨n+1,Nat.cast_succ (R:=ℕ∞) n ▸ le_add_self,Ideal.Quotient.mk P,h.1,
        RingHom.isIntegral_of_surjective _ h.2⟩
    obtain ⟨F,hF,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot he
    let A := MvPolynomial (Fin n) k
    let e := ((NoetherNormalization.varChange F).trans (MvPolynomial.finSuccEquiv k n)).toRingEquiv
    let Q : Ideal A[X] := P.map e
    haveI : Q.IsPrime := map_isPrime_of_equiv e
    let r : A →+* A[X] ⧸ Q := (Ideal.Quotient.mk Q).comp C
    let p := RingHom.ker r
    have hp : p=Q.under A := by
      ext a
      change Ideal.Quotient.mk Q (C a) = 0 ↔ C a∈Q
      exact Ideal.Quotient.eq_zero_iff_mem
    haveI : p.IsPrime := RingHom.ker_isPrime _
    have hu : IsUnit (e F).leadingCoeff :=
      NoetherNormalization.varChange_leadingCoeff_isUnit F hne
    have hq : e F ∈ Q := mem_map_of_mem _ hF
    have hr : r.IsIntegral := (monic_of_isUnit_leadingCoeff_inv_smul hu).quotient_isIntegral
      (Submodule.smul_of_tower_mem _ hu.unit⁻¹.val hq)
    have hd : p.map C < Q := by
      refine lt_of_le_of_ne (by rw [hp,under_def,Polynomial.algebraMap_eq]; exact map_comap_le) ?_
      intro eq
      rw [←eq,mem_map_C_iff] at hq
      exact IsPrime.ne_top' <| eq_top_of_isUnit_mem p (hq (e F).natDegree) hu
    have hl : p.height + 1 ≤ P.height := by
      have h₁ := Ideal.height_add_one_le_of_lt_of_isPrime hd
      have h₂ : p.height ≤ (p.map C).height := by
        haveI : (p.map C).LiesOver p := by
          constructor
          ext a
          simp [under_def,Polynomial.algebraMap_eq,mem_map_C_iff,coeff_C]
          constructor
          · intro ha i
            split
            · exact ha
            exact p.zero_mem
          exact fun h => by simpa using h 0
        rw [height_eq_height_add_of_liesOver_of_hasGoingDown p (p.map C)]
        exact le_self_add
      exact (add_le_add_left h₂ 1).trans (h₁.trans (e.height_map P).le)
    obtain ⟨s,hs,f,hi,hfi⟩ := ih p
    let ψ := (Ideal.quotientEquiv P Q e rfl).symm
    clear_value e
    have hz := @rise_integral A (A[X] ⧸ Q) (MvPolynomial (Fin (n+1)) k ⧸ P) (MvPolynomial (Fin s) k) _ _ _ _ r hr ψ f hi hfi
    refine ⟨s,?_,hz⟩
    rw [Nat.cast_succ]
    calc
      _ ≤ p.height+s+1 := add_le_add_left hs 1
      _ = p.height+1+s := add_right_comm .. 
      _ ≤ _ := add_le_add_left hl _

end
section
open Ideal
variable {k : Type} [Field k] {n : ℕ}
set_option maxHeartbeats 440000
set_option maxRecDepth 12000
private theorem height_at_integral {A : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    (f : MvPolynomial (Fin n) k →+* A) (hf : Function.Injective f) (hi : f.IsIntegral)
    (M : Ideal A) [M.IsMaximal] : (n:ℕ∞) ≤ M.height := by
  let B := MvPolynomial (Fin n) k
  letI : Algebra B A := f.toAlgebra
  haveI : FaithfulSMul B A := (faithfulSMul_iff_algebraMap_injective B A).mpr hf
  haveI : Algebra.IsIntegral B A := ⟨hi⟩
  haveI : (M.under B).IsMaximal := IsMaximal.under B M
  have hm := height_at_max (M.under B)
  rw [height_eq_height_add_of_liesOver_of_hasGoingDown (M.under B) M]
  exact hm.trans le_self_add

theorem not_max {P Q : Ideal (MvPolynomial (Fin 4) k)}
    [P.IsPrime] (hp : P.height≤2) {x : MvPolynomial (Fin 4) k}
    (hq : Q ∈ (P ⊔ span {x}).minimalPrimes) : ¬Q.IsMaximal := by
  intro h
  have hQ := Ideal.map_height_le_one_of_mem_minimalPrimes hq
  obtain ⟨s,hs,f,hf,hi⟩ := lower P
  haveI : (Q.map (Ideal.Quotient.mk P)).IsMaximal := by
    refine .map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective ?_
    rw [Ideal.mk_ker]
    exact le_sup_left.trans hq.1.2
  have h₁ := height_at_integral f hf hi (Q.map (Ideal.Quotient.mk P))
  have hn := hs.trans (add_le_add hp (h₁.trans hQ))
  exact (by decide : ¬(4:ℕ∞)≤2+1) (by simpa using hn)
end
section
open Finset Module Generic.Budget MvPolynomial
open scoped Classical
variable {k R : Type} [Field k] [CommRing R] [Algebra k R]
  [IsDomain R] [IsNoetherianRing R] [UniqueFactorizationMonoid R]
  {α ι : Type*} {Γ : Finset α}
  {W : Filtered k R} {Λ : Finset α} {I : Finset ι} {φ : α → R →ₐ[k] k} {hit : ι → α → Prop}
  {C : ℕ}
set_option maxHeartbeats 1850000
set_option maxRecDepth 12000
private theorem visible {W : Filtered k (MvPolynomial (Fin 4) k)}
    (hw : ∀ i, «X» i ∈ W.W 194310) (φ : MvPolynomial (Fin 4) k →ₐ[k] k)
    {P : Ideal (MvPolynomial (Fin 4) k)} (hp : P.IsPrime)
    (hm : ¬P.IsMaximal) : ∃ f ∈ W.W 194310, φ f = 0 ∧ f ∉ P := by
  have hc (c : k) : MvPolynomial.C c ∈ W.W 194310 := by
    rw [show (MvPolynomial.C c : MvPolynomial (Fin 4) k) = c • (1 : MvPolynomial (Fin 4) k) by
      rw [smul_eq_C_mul,mul_one]]
    exact (W.W 194310).smul_mem _ (W.mono (by decide : 0 ≤ 194310) W.one)
  by_contra! hs
  have hm' (i : Fin 4) : «X» i - MvPolynomial.C (φ («X» i)) ∈ P := by
    apply hs _ ((W.W 194310).sub_mem (hw i) (hc _))
    rw [map_sub,show φ (MvPolynomial.C (φ («X» i)))=φ («X» i) from φ.commutes _,sub_self]
  have he : Ideal.Quotient.mk P = ((Ideal.Quotient.mk P).comp MvPolynomial.C).comp φ.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro x
      change _ = Ideal.Quotient.mk P (MvPolynomial.C (φ (MvPolynomial.C x)))
      rw [show φ (MvPolynomial.C x)=x from φ.commutes _]
    exact fun i => Ideal.Quotient.eq.mpr (hm' i)
  have hk : RingHom.ker φ ≤ P := by
    intro x hx
    rw [←Ideal.Quotient.eq_zero_iff_mem,he,RingHom.comp_apply]
    have hz : φ.toRingHom x = 0 := RingHom.mem_ker.mp hx
    rw [hz,map_zero]
  have hs : Function.Surjective φ := fun x => ⟨MvPolynomial.C x,φ.commutes x⟩
  have hmax : (RingHom.ker φ).IsMaximal := RingHom.ker_isMaximal_of_surjective φ hs
  exact hm ((hmax.eq_of_le hp.ne_top hk) ▸ hmax)

private theorem rise {P : Ideal R} {d : ℕ}
    (hN : I.card ≤ 262144)
    (hA : ∀ z ∈ Λ, 178304 ≤ (I.filter fun i => hit i z).card)
    (hd : ∀ z ∈ Λ, ∀ w ∈ Λ, z ≠ w → (I.filter fun i => hit i z ∧ hit i w).card ≤ 132162)
    (ht : Tests (fast W) Λ I φ hit) (hf : ∀ z∈Λ, ∃ f ∈ W.W 194310, φ z f = 0 ∧ f ∉ P)
    (hs : Γ ⊆ Λ) (hp : P.IsPrime)
    (ha : ∀ z∈Γ, P ≤ RingHom.ker (φ z))
    (next : ∀ f : R, ∀ Q ∈ (P ⊔ Ideal.span ({f} : Set R)).minimalPrimes, ∀ A ⊆ Γ,
      (∀ z∈A, Q ≤ RingHom.ker (φ z)) → Lower W Q A d C) :
    Lower W P Γ (d+1) ((d+1)*((2*194310)*C)) := by
  by_cases h₁ : 1 < Γ.card
  · obtain ⟨b,f,T,hb,hf₁,hf₂,hT,hf₃,hcount⟩ := ht.cut hs ha hN hA hd h₁
    have hc : Γ.card*(2*b) ≤ 2*194310*T.card := by
      rw [mul_left_comm, mul_assoc]
      exact Nat.mul_le_mul_left 2 hcount
    exact Lower.up hp (fun z hz => ha z (hT hz)) (b:=2*b) hf₁ hf₂ hf₃
      (by omega) hc (fun Q hQ A hAT => next f Q hQ A (hAT.trans hT))
  by_cases h₀ : Γ=∅
  · exact Lower.empty h₀
  obtain ⟨z,hz⟩ := card_eq_one.mp (show Γ.card=1 by
    have hx := card_pos.mpr (nonempty_iff_ne_empty.mpr h₀)
    omega)
  obtain ⟨f,hf₁,hf₂,hf₃⟩ := hf z (hs (by simp [hz]))
  have ha' (w : α) (hw : w∈Γ) : φ w f=0 := by
    have : w=z := by simpa [hz] using hw
    exact this.symm ▸ hf₂
  exact Lower.up hp ha hf₁ hf₃ ha' (by decide) (by omega) (next f)

variable {W₄ : Filtered k (MvPolynomial (Fin 4) k)}
  {φ₄ : α → MvPolynomial (Fin 4) k →ₐ[k] k}

theorem middle {P : Ideal (MvPolynomial (Fin 4) k)}
    (hN : I.card ≤ 262144)
    (hA : ∀ z ∈ Λ, 178304 ≤ (I.filter fun i => hit i z).card)
    (hd : ∀ z ∈ Λ, ∀ w ∈ Λ, z ≠ w → (I.filter fun i => hit i z ∧ hit i w).card ≤ 132162)
    (hi : Set.InjOn φ₄ ↑Λ) (ht : Tests (fast W₄) Λ I φ₄ hit) (hf : ∀ i,«X» i ∈ W₄.W 194310)
    (hs : Γ ⊆ Λ) (hp : P.IsPrime) (hh : P.height ≤ 2)
    (ha : ∀ z∈Γ, P ≤ RingHom.ker (φ₄ z)) :
    Lower W₄ P Γ 2 (2*(2*194310)^2) := by
  have hn : ¬P.IsMaximal := by
    intro hm
    have he := (height_at_max P).trans hh
    norm_num at he
  refine rise (d:=1) (C:=1*((2*194310)*1)) hN hA hd ht
    (fun z _ => visible hf (φ₄ z) hp hn) hs hp ha ?_
  intro f Q hQ B hB hb
  refine rise (d:=0) (C:=1) hN hA hd ht
    (fun z _ => visible hf (φ₄ z) hQ.1.1 (not_max hh hQ)) (hB.trans hs) hQ.1.1 hb ?_
  intro F J hJ A hA₀ hh'
  exact Lower.points hh' (hi.mono (fun _ hz => hs (hB (hA₀ hz))))

end
section
open Filtered Generic.Budget
open Finset Module
open scoped Classical
variable {k R : Type} [Field k] [CommRing R] [Algebra k R]
  {ι : Type*} [Fintype ι]
variable (W : Filtered k R)
set_option maxHeartbeats 1700000
set_option maxRecDepth 13000
private theorem rank_union (P : Ideal R)
    (Q : ι → Ideal R) (hq : ∀ i, (Q i).IsPrime) (hle : ∀ i, P ≤ Q i)
    (w : ι → R) (hw : ∀ i, w i ∉ Q i) (hw' : ∀ i j, i≠j → w i∈Q j)
    (hfit : ∀ i, ∃ d : ℕ, w i ∈ W.W d)
    : ∃ c : ℕ, ∀ n : ℕ, (∑ i, W.width (Q i) n) ≤ W.width P (n+c) := by
  choose d hd using hfit
  let c := univ.sup d
  have hc (i : ι) : w i ∈ W.W c := W.mono (le_sup (mem_univ i)) (hd i)
  refine ⟨c,fun n => ?_⟩
  let B := W.layer P (n+c)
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
    have hm : (∑ i, w i*r i) ∈ W.W (n+c) := by
      refine (W.W _).sum_mem fun i _ => ?_
      exact W.mono (by omega : c+n≤n+c) (W.mul (hc i) (hr i))
    refine ⟨⟨_,⟨⟨_,hm⟩,rfl⟩⟩,?_⟩
    funext i
    change Ideal.Quotient.mk (Q i) (∑ j,w j*r j)=Ideal.Quotient.mk (Q i) (w i)*(u i).1
    rw [map_sum,Fintype.sum_eq_single i,map_mul,he]
    intro j hj
    rw [map_mul,Ideal.Quotient.eq_zero_iff_mem.mpr (hw' j i hj),zero_mul]
  have h₁ := Submodule.finrank_mono hrow
  rw [LinearMap.finrank_range_of_inj hL,Module.finrank_pi_fintype] at h₁
  exact h₁.trans T.finrank_range_le

variable {α : Type*} {φ : α → R →ₐ[k] k}
variable {W : Filtered k R} {T : Finset α}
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

private theorem glue [IsNoetherianRing R] {d C : ℕ}
    (J : Ideal R) (hh : ∀ z∈T, J ≤ RingHom.ker (φ z))
    (hchild : ∀ Q ∈ J.minimalPrimes, ∀ A ⊆ T,
      (∀ z∈A, Q ≤ RingHom.ker (φ z)) → Lower W Q A d C) :
    Lower W J T d C := by
  let fin := Ideal.finite_minimalPrimes_of_isNoetherianRing R J
  let S := fin.toFinset
  let Q : S → Ideal R := fun i => i.val
  have hS (p : Ideal R) (h : p∈S) : p∈J.minimalPrimes := fin.mem_toFinset.mp h
  have hq (i : S) : (Q i).IsPrime := (hS _ i.2).1.1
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
  obtain ⟨c,hc'⟩ := rank_union W J Q hq (fun i => (hS _ i.2).1.2) w hw hw' hfit
  let A (i : S) := T.filter fun z => Q i ≤ RingHom.ker (φ z)
  have hall : T.card ≤ ∑ i : S, (A i).card := by
    refine (card_le_card ?_).trans (card_biUnion_le)
    intro z hz
    haveI : (RingHom.ker (φ z)).IsPrime := RingHom.ker_isPrime _
    have hle := hh z hz
    obtain ⟨p,hm,hq'⟩ := Ideal.exists_minimalPrimes_le hle
    exact mem_biUnion.mpr ⟨⟨p,fin.mem_toFinset.mpr hm⟩,mem_univ _,mem_filter.mpr ⟨hz,hq'⟩⟩
  have hl (i : S) : Lower W (Q i) (A i) d C :=
    hchild _ (hS _ i.2) _ (filter_subset ..) (fun _ hz => (mem_filter.mp hz).2)
  choose l hl' using (show ∀ i : S, ∃ e : ℕ, ∀ n : ℕ, (A i).card*n^d ≤
    C*W.width (Q i) (n+e) from hl)
  let m := univ.sup l
  refine ⟨m+c, fun n => ?_⟩
  rw [←add_assoc n m c]
  have ha : T.card*n^d ≤ C*(∑ i, W.width (Q i) (n+m)) := by
    refine (Nat.mul_le_mul_right _ hall).trans ?_
    rw [sum_mul,mul_sum]
    exact sum_le_sum fun i hi => (hl' i n).trans (Nat.mul_le_mul_left _ (W.width_mono _
      (Nat.add_le_add_left (le_sup hi) n)))
  exact ha.trans (Nat.mul_le_mul_left C (hc' (n+m)))

variable {Λ : Finset α} {κ : Type*}
  {I : Finset κ} {hit : κ → α → Prop}
local notation "Four" => MvPolynomial (Fin 4) k
variable {A : Filtered k (MvPolynomial (Fin 4) k)} {ψ : α → MvPolynomial (Fin 4) k →ₐ[k] k}

theorem pair
    (hN : I.card ≤ 262144)
    (hA : ∀ z ∈ Λ, 178304 ≤ (I.filter fun i => hit i z).card)
    (hd : ∀ z ∈ Λ, ∀ w ∈ Λ, z ≠ w → (I.filter fun i => hit i z ∧ hit i w).card ≤ 132162)
    (hi : Set.InjOn ψ ↑Λ) (ht : Tests (Generic.Budget.fast A) Λ I ψ hit)
    (hf : ∀ i, MvPolynomial.X i ∈ A.W 194310) (F G : Four)
    (he : ∀ z∈Λ, ψ z F=0) (hg : ∀ z∈Λ, ψ z G=0) :
    Lower A (Ideal.span {F,G}) Λ 2 (2*(2*194310)^2) := by
  refine glue _ (φ:=ψ) ?_ ?_
  · intro z hz
    rw [Ideal.span_le]
    rintro x (rfl|hx)
    · exact RingHom.mem_ker.mpr (he z hz)
    rw [Set.mem_singleton_iff] at hx
    subst x
    exact RingHom.mem_ker.mpr (hg z hz)
  intro P hp Ω hs hΩ
  refine middle hN hA hd hi ht hf hs hp.1.1 ?_ hΩ
  have h := (Set.finite_singleton F).insert G
  rw [Set.pair_comm] at h
  apply (Ideal.height_le_ncard_of_mem_minimalPrimes_span h hp).trans
  by_cases eq : F=G
  · subst G
    simp
  simp [Set.ncard_pair eq]

end
section
open MvPolynomial Module Finset
open scoped Classical
section
variable {k : Type} [Field k]
section
set_option maxHeartbeats 950000
set_option maxRecDepth 9500
abbrev Rect := Fin 4 → ℕ
abbrev Wide (k : Type) [Field k] := MvPolynomial (Fin 4) k

def sizes (F : Wide k) : Rect := fun i => degreeOf i F
def slots (b : Rect) : Set (Fin 4 →₀ ℕ) := {u | ∀i, u i ≤ b i}
def room (k : Type) [Field k] (b : Rect) : Submodule k (Wide k) := restrictSupport k (slots b)
def cap (b : Rect) := ∏ i, (b i + 1)
theorem mem_room {b : Rect} {F : Wide k} : F ∈ room k b ↔ sizes F ≤ b := by
  change (↑F.support ⊆ slots b) ↔ (∀ i,degreeOf i F ≤ b i)
  exact ⟨fun h i => degreeOf_le_iff.mpr fun m hm => h hm i,
    fun h m hm i => degreeOf_le_iff.mp (h i) m hm⟩

def slots_equiv (b : Rect) : (slots b) ≃ ((i : Fin 4) → Fin (b i + 1)) where
  toFun u i := ⟨u.1 i,Nat.lt_succ_of_le (u.2 i)⟩
  invFun f := ⟨Finsupp.equivFunOnFinite.symm (fun i => (f i).val),fun i => by simpa using Nat.le_of_lt_succ (f i).isLt⟩
  left_inv u := by ext i; simp
  right_inv f := by ext i; simp

instance slot_finite (b : Rect) : Fintype (slots b) :=
  Fintype.ofEquiv _ (slots_equiv b).symm
instance room_finite (b : Rect) : Module.Finite k (room k b) :=
  Module.Finite.of_basis (basisRestrictSupport k (slots b))
theorem room_size (k : Type) [Field k] (b : Rect) :
    finrank k (room k b) = cap b := by
  rw [room,finrank_eq_card_basis (basisRestrictSupport k (slots b)),
    Fintype.card_congr (slots_equiv b),Fintype.card_pi]
  simp [cap]

def levels (k : Type) [Field k] (a : Rect) (ha : ∀i, 0 < a i) :
    Filtered k (Wide k) where
  W n := room k (fun i => a i*n)
  finite n := room_finite _
  mono := by
    intro n m h F hF
    exact mem_room.mpr ((mem_room.mp hF).trans fun i => Nat.mul_le_mul_left _ h)
  one := mem_room.mpr fun i => by simp [sizes]
  mul := by
    intro n m F G hF hG
    exact mem_room.mpr fun i =>
      (degreeOf_mul_le ..).trans ((Nat.add_le_add (mem_room.mp hF i) (mem_room.mp hG i)).trans
        (Nat.mul_add ..).ge)
  all F := by
    refine ⟨univ.sup (sizes F),1,isUnit_one,?_⟩
    rw [one_mul]
    exact mem_room.mpr fun i => (le_sup (mem_univ i)).trans (Nat.le_mul_of_pos_left _ (ha i))

theorem levels_var (a : Rect) (ha : ∀i, 0 < a i) (i : Fin 4) :
    «X» i ∈ (levels k a ha).W 2 := by
  refine mem_room.mpr fun j => ?_
  have h := ha j
  dsimp [sizes]
  rw [degreeOf_X]
  split <;> omega
end
section
variable {b : Rect} {F G : Wide k}
set_option maxHeartbeats 950000
set_option maxRecDepth 9500
private def mulRoom (F : Wide k) (hb : sizes F ≤ b) :
    room k (b-sizes F) →ₗ[k] room k b :=
  ((LinearMap.mulLeft k F).comp (room k (b-sizes F)).subtype).codRestrict _
    fun g => mem_room.mpr fun i => by
      change degreeOf i (F*g.1) ≤ b i
      apply (degreeOf_mul_le ..).trans
      have hg : sizes g.1 i ≤ b i-sizes F i := mem_room.mp g.2 i
      have hh : sizes F i ≤ b i := hb i
      change sizes F i + sizes g.1 i ≤ b i
      omega

private theorem step (hb : sizes F + sizes G ≤ b) :
    sizes F ≤ b ∧ sizes G ≤ b ∧ sizes F ≤ b-sizes G ∧ sizes G ≤ b-sizes F := by
  have h := fun i => show sizes F i + sizes G i ≤ b i from hb i
  constructor
  · intro i
    exact (Nat.le_add_right ..).trans (h i)
  refine ⟨fun i => (Nat.le_add_left ..).trans (h i),?_,?_⟩
  · intro i
    change _ ≤ b i - sizes G i
    have := h i
    omega
  · intro i
    change _ ≤ b i - sizes F i
    have := h i
    omega

private theorem rank_ker (hb : sizes F + sizes G ≤ b)
    (hr : IsRelPrime F G) (hf : F ≠ 0) (hg : G ≠ 0)
    (T : room k (b-sizes F) × room k (b-sizes G) →ₗ[k] room k b)
    (ht : ∀ z, (T z).val = F*z.1.val - G*z.2.val) :
    finrank k (LinearMap.ker T) ≤ cap (b-sizes F-sizes G) := by
  obtain ⟨_,_,h₁,h₂⟩ := step hb
  let D := room k (b-sizes F-sizes G)
  let U : D →ₗ[k] room k (b-sizes F) := mulRoom G h₂
  have hh : sizes F ≤ b - sizes G := h₁
  let V : D →ₗ[k] room k (b-sizes G) :=
    ((LinearMap.mulLeft k F).comp D.subtype).codRestrict _ fun g => by
      have he : b-sizes F-sizes G=b-sizes G-sizes F := by
        ext i
        simp only [Pi.sub_apply]
        omega
      have hd : g.val ∈ room k (b-sizes G-sizes F) := he ▸ g.2
      exact (mulRoom F hh ⟨g.1,hd⟩).2
  have hker : LinearMap.ker T ≤ LinearMap.range (U.prod V) := by
    intro z hz
    have he : F*z.1.val = G*z.2.val := sub_eq_zero.mp
      ((ht z).symm.trans (congrArg Subtype.val (LinearMap.mem_ker.mp hz)))
    have hd : G ∣ z.1.val := hr.symm.dvd_of_dvd_mul_left ⟨_,he⟩
    obtain ⟨r,hr⟩ := hd
    have hr' : z.2.val=F*r := mul_left_cancel₀ hg (by rw [←he,hr,mul_left_comm])
    have hr₀ : r∈D := by
      by_cases hn : r=0
      · rw [hn];exact D.zero_mem
      refine mem_room.mpr fun i => ?_
      have hm := mem_room.mp z.1.2 i
      change degreeOf i z.1.val ≤ b i-sizes F i at hm
      rw [hr,degreeOf_mul_eq hg hn] at hm
      change degreeOf i r ≤ b i-sizes F i-degreeOf i G
      omega
    refine ⟨⟨r,hr₀⟩,?_⟩
    exact Prod.ext (Subtype.ext hr.symm) (Subtype.ext hr'.symm)
  exact (Submodule.finrank_mono hker).trans
    ((U.prod V).finrank_range_le.trans (room_size ..).le)

theorem width_box (hb : sizes F + sizes G ≤ b)
    (hr : IsRelPrime F G) (hf : F ≠ 0) (hg : G ≠ 0)
    (W : Filtered k (Wide k)) (n : ℕ) (hw : W.W n=room k b) :
    W.width (Ideal.span {F,G}) n + cap (b-sizes F)+cap (b-sizes G) ≤
      cap b+cap (b-sizes F-sizes G) := by
  let J := Ideal.span ({F,G}:Set (Wide k))
  obtain ⟨hu,hv,_⟩ := step hb
  let U := room k (b-sizes F)
  let V := room k (b-sizes G)
  let T : U × V →ₗ[k] room k b :=
    ((mulRoom F hu).comp (LinearMap.fst k U V)) -
    ((mulRoom G hv).comp (LinearMap.snd k U V))
  let π := (Ideal.Quotient.mkₐ k J).toLinearMap.comp (room k b).subtype
  have ht : ∀ z, (T z).val = F*z.1.val - G*z.2.val := fun _ => rfl
  have hn : LinearMap.range T ≤ LinearMap.ker π := by
    rintro _ ⟨z,rfl⟩
    apply LinearMap.mem_ker.mpr
    exact Ideal.Quotient.eq_zero_iff_mem.mpr <| J.sub_mem
      (J.mul_mem_right _ (Ideal.subset_span (by simp : F ∈ ({F,G}:Set (Wide k)))))
      (J.mul_mem_right _ (Ideal.subset_span (by simp : G ∈ ({F,G}:Set (Wide k)))))
  have hk := Submodule.finrank_mono hn
  have hc : finrank k T.ker ≤ cap (b-sizes F-sizes G) := rank_ker hb hr hf hg T ht
  have hs := T.finrank_range_add_finrank_ker
  have hp := π.finrank_range_add_finrank_ker
  rw [Module.finrank_prod,show finrank k U = cap (b-sizes F) from room_size ..,
    show finrank k V = cap (b-sizes G) from room_size ..] at hs
  rw [room_size] at hp
  have hw' : W.width J n=finrank k (LinearMap.range π) := by
    unfold Filtered.width Filtered.layer Filtered.sectionMap
    rw [hw]
  change W.width J n + _ + _ ≤ _
  rw [hw']
  omega
end
end
section
set_option maxHeartbeats 900000
set_option maxRecDepth 9500
private structure Cost (l f g h r a b c : ℕ) : Prop where
  upper : h≤r
  first : f≤l+a
  second : g≤l+b
  side : h≤g+a
  other : h≤f+b
  total : h+l≤f+g+c
  lf : l≤f
  lg : l≤g
  fh : f≤h
  gh : g≤h

private theorem Cost.pre {l f g h r a b c : ℕ}
    (z : Cost l f g h r a b c) (u x y q : ℕ) (hu : u+x+y≤q) :
    Cost (u*l) ((u+x)*f) ((u+y)*g) ((u+x+y)*h) (q*r)
      (q*a+x*r) (q*b+y*r) (q*c+y*a+x*b) := by
  have hz := z.upper
  have hf := z.fh.trans hz
  have hg := z.gh.trans hz
  have ha := Nat.mul_le_mul_right a hu
  have hb := Nat.mul_le_mul_right b hu
  refine ⟨Nat.mul_le_mul hu hz,?_,?_,?_,?_,?_,Nat.mul_le_mul (Nat.le_add_right ..) z.lf,
    Nat.mul_le_mul (Nat.le_add_right ..) z.lg,Nat.mul_le_mul (Nat.le_add_right ..) z.fh,
    Nat.mul_le_mul (by omega) z.gh⟩
  · rw [add_mul]
    have hm := Nat.mul_le_mul_left u z.first
    rw [mul_add] at hm
    rw [add_mul,add_mul] at ha
    have := Nat.mul_le_mul_left x hf
    omega
  · rw [add_mul]
    have hm := Nat.mul_le_mul_left u z.second
    rw [mul_add] at hm
    rw [add_mul,add_mul] at hb
    have := Nat.mul_le_mul_left y hg
    omega
  · rw [add_right_comm,add_mul]
    have hm := Nat.mul_le_mul_left (u+y) z.side
    rw [mul_add] at hm
    rw [add_right_comm,add_mul] at ha
    have := Nat.mul_le_mul_left x hz
    omega
  · rw [add_mul]
    have hm := Nat.mul_le_mul_left (u+x) z.other
    rw [mul_add] at hm
    rw [add_mul] at hb
    have := Nat.mul_le_mul_left y hz
    omega
  have hm := Nat.mul_le_mul_left (u+x+y) z.total
  have h₁ := Nat.mul_le_mul_left y z.first
  have h₂ := Nat.mul_le_mul_left x z.second
  have h₃ := Nat.mul_le_mul_right c hu
  simp only [mul_add,add_mul] at hm h₁ h₂ h₃ ⊢
  omega

def mix (r f g : Rect) :=
  (f 0*g 1+g 0*f 1)*r 2*r 3 + (f 0*g 2+g 0*f 2)*r 1*r 3 +
  (f 0*g 3+g 0*f 3)*r 1*r 2 + (f 1*g 2+g 1*f 2)*r 0*r 3 +
  (f 1*g 3+g 1*f 3)*r 0*r 2 + (f 2*g 3+g 2*f 3)*r 0*r 1

theorem mix_mono {r f g F G : Rect} (h : f≤F) (k : g≤G) : mix r f g ≤ mix r F G := by
  unfold mix
  gcongr <;> first | apply h | apply k

theorem mix_bound (b f g r : Rect) (hb : f+g≤b) (hr : ∀i,b i+1≤r i) :
    cap b+cap (b-f-g) ≤ cap (b-f)+cap (b-g)+mix r f g := by
  let u : Rect := fun i => (b-f-g) i + 1
  have h (i : Fin 4) : u i+f i+g i = b i+1 := by
    have he : f i+g i≤b i := hb i
    dsimp [u]
    omega
  have h₁ (i : Fin 4) : u i+f i=(b-g) i+1 := by
    have he : f i+g i≤b i := hb i
    dsimp [u];omega
  have h₂ (i : Fin 4) : u i+g i=(b-f) i+1 := by
    have he : f i+g i≤b i := hb i
    dsimp [u];omega
  have hi (i : Fin 4) := (h i).le.trans (hr i)
  have hc : Cost 1 1 1 1 1 0 0 0 := by constructor <;> decide
  have H := ((((hc.pre _ _ _ _ (hi 3)).pre _ _ _ _ (hi 2)).pre _ _ _ _ (hi 1)).pre
    _ _ _ _ (hi 0)).total
  simp only [h] at H
  simp only [h₁,h₂,mul_one,mul_zero,zero_add,add_zero] at H
  unfold cap mix
  simp only [Fin.prod_univ_four,Pi.sub_apply]
  dsimp [u] at H
  convert H using 1 <;> ring

end
end
section
open MvPolynomial Module Finset Generic.Budget
open scoped Classical
variable {k : Type} [Field k] {F G : Wide k} {ι α : Type}
    {I : Finset α} {Γ : Finset ι} {site value : α → k}
    {g : ι → Polynomial k} {ψ : ι → Wide k →ₐ[k] k}
set_option maxHeartbeats 1100000
set_option maxRecDepth 11000
private theorem limit {A B c : ℕ} (h : ∀n, A*n^2 ≤ B*(n+c)^2) : A≤B := by
  apply cube_limit (c:=c)
  intro n
  rw [show 3=2+1 from rfl,pow_succ n 2,pow_succ (n+c) 2]
  rw [←mul_assoc,←mul_assoc B]
  exact Nat.mul_le_mul (h n) (Nat.le_add_right ..)

private theorem mix_bound_width (a : Rect) (ha : ∀ i, 0<a i) (r t : Rect)
    (hf : F≠0) (hg : G≠0) (hr : IsRelPrime F G) (hF : sizes F ≤ r) (hG : sizes G ≤ t)
    (C : ℕ) (hl : Lower (levels k a ha) (Ideal.span {F,G}) Γ 2 C) :
    Γ.card≤C*mix a r t := by
  obtain ⟨c,hc⟩ := hl
  let b := univ.sup (sizes F + sizes G)
  apply limit (c:=b+c+1)
  intro n
  let m := n+b+c
  let v : Rect := fun i => a i * m
  let w : Rect := fun i => a i * (m+1)
  have hv : sizes F + sizes G ≤ v := by
    intro i
    apply le_trans (le_sup (mem_univ i) : (sizes F + sizes G) i ≤ b)
    exact le_trans (by unfold m;omega : b ≤ m) (Nat.le_mul_of_pos_left _ (ha i))
  have hw (i : Fin 4) : v i+1 ≤ w i := by
    unfold v w
    rw [mul_add (a i) m 1,mul_one]
    exact Nat.add_le_add_left (ha i) _
  have hwidth : (levels k a ha).width (Ideal.span {F,G}) m ≤ mix w (sizes F) (sizes G) := by
    have h := width_box hv hr hf hg (levels k a ha) m rfl
    have hh := mix_bound _ _ _ _ hv hw
    omega
  calc
    Γ.card * n ^ 2 ≤ Γ.card * (n+b) ^ 2 := by gcongr; omega
    _ ≤ C * (levels k a ha).width (Ideal.span {F,G}) m := hc (n+b)
    _ ≤ C * mix w r t := Nat.mul_le_mul_left _ (hwidth.trans (mix_mono hF hG))
    _ = C * mix a r t * (m+1)^2 := by unfold w mix;ring
    _ = _ := by rw [show m+1=n+(b+c+1) by unfold m;omega]

theorem project (a : Rect) (ha : ∀ i, 0<a i) (r t : Rect)
    (hf : F≠0) (hg : G≠0) (hr : IsRelPrime F G) (hF : sizes F ≤ r) (hG : sizes G ≤ t)
    (hN : I.card ≤ 262144)
    (hA : ∀ z∈Γ,178304 ≤ (I.filter fun i => (g z).eval (site i)=value i).card)
    (ho : ∀ z∈Γ, ∀ w∈Γ, z ≠ w →
      (I.filter fun i => (g z).eval (site i)=value i ∧ (g w).eval (site i)=value i).card ≤132162)
    (hs : Set.InjOn site ↑I) (hz : ∀i∈I, site i ≠ 0)
    (hd : ∀ z∈Γ,(g z).natDegree≤132162) (hi : Set.InjOn g ↑Γ)
    (hp : Covers (Generic.Budget.fast (levels k a ha)) Γ ψ g)
    (he : ∀ z∈Γ, ψ z F=0) (he' : ∀ z∈Γ, ψ z G=0) :
    Γ.card≤2*(2*194310)^2*mix a r t :=
  mix_bound_width a ha r t hf hg hr hF hG _
    (pair hN hA ho (hp.inj hd hi) (hp.tests hd I site value hs hz) (fun i => (levels k a ha).mono (by decide : 2≤194310) (levels_var _ _ i)) F G he he')

end
section
open MvPolynomial Module Finset Cramer
open scoped Classical
section
variable {k : Type} [Field k] {P Q : Poly k}
local notation "pc" => Polynomial.C
set_option maxHeartbeats 980000
set_option maxRecDepth 12500
def track (y : Polynomial k) (s t : k) : Poly k →+* Polynomial k :=
  eval ![y,y.derivative,pc s,pc t]
def dx (P : Poly k) : Poly k := ∑ m∈P.support,monomial m (P.coeff m).derivative

theorem coeff_dx (P : Poly k) (m : Fin 4 →₀ ℕ) : (dx P).coeff m=(P.coeff m).derivative := by
  rw [dx,coeff_sum]
  simp only [coeff_monomial, sum_ite_eq',sum_ite_eq]
  split
  · rfl
  next h => rw [notMem_support_iff.mp h,map_zero]

theorem dx_C (a : Polynomial k) : dx (C a : Poly k)=C a.derivative := by
  apply MvPolynomial.ext
  intro m
  rw [coeff_dx,coeff_C,coeff_C]
  split <;> simp

theorem dx_add (P Q : Poly k) : dx (P+Q)=dx P+dx Q := by
  apply MvPolynomial.ext
  intro m
  simp [coeff_dx]

theorem dx_mul_X (P : Poly k) (i : Fin 4) : dx (P*«X» i)=dx P*«X» i := by
  apply MvPolynomial.ext
  intro m
  rw [coeff_dx,coeff_mul_X',coeff_mul_X']
  split
  · exact (coeff_dx _ _).symm
  exact map_zero _

theorem dx_bound (P : Poly k) (i : Fin 4) : degreeOf i (dx P) ≤ degreeOf i P := by
  apply degreeOf_le_iff.mpr
  intro m hm
  apply monomial_le_degreeOf
  by_contra h
  exact mem_support_iff.mp hm (by rw [coeff_dx,notMem_support_iff.mp h,map_zero])

theorem part_bound (P : Poly k) (i j : Fin 4) :
    degreeOf i (pderiv j P) ≤ degreeOf i P - (if i=j then 1 else 0) := by
  apply degreeOf_le_iff.mpr
  intro m hm
  have hv : m + Finsupp.single j 1 ∈ P.support := by
    by_contra h
    exact mem_support_iff.mp hm (by rw [coeff_pderiv,notMem_support_iff.mp h]; simp)
  have hh := monomial_le_degreeOf i hv
  simp only [Finsupp.add_apply,Finsupp.single_apply,eq_comm (a:=j)] at hh
  split <;> split_ifs at hh <;> omega

theorem chain (y : Polynomial k) (s t : k) (P : Poly k) :
    (track y s t P).derivative = track y s t (dx P) +
      y.derivative * track y s t (pderiv 0 P) +
      y.derivative.derivative * track y s t (pderiv 1 P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [track,dx_C]
  | add P Q ih jh =>
    rw [map_add,map_add,ih,jh,dx_add,map_add,map_add,map_add,map_add,map_add]
    ring
  | mul_X P i ih =>
    rw [map_mul,Polynomial.derivative_mul,ih,dx_mul_X,map_mul,pderiv_mul,pderiv_mul]
    fin_cases i <;> simp [track,pderiv_X,Pi.single_apply] <;> ring
end
section
variable {k : Type} [Field k] {F : Poly k}
set_option maxHeartbeats 890000
set_option maxRecDepth 9000
def disc (F : Poly k) := (pderiv 1 F)^2 - 2*F*(pderiv 1 (pderiv 1 F))
def edge (F : Poly k) := pderiv 1 F*«X» 1 - 2*F
def drive (F : Poly k) := -(pderiv 1 F*dx F+edge F*pderiv 0 F)

theorem drive_eq {y : Polynomial k} {s t : k} (h : track y s t F=0) :
    track y s t (disc F) * y.derivative.derivative = track y s t (drive F) := by
  have he := chain y s t F
  rw [h,map_zero] at he
  have hv : track y s t («X» 1)=y.derivative := by simp [track]
  simp only [disc,drive,edge,map_sub,map_pow,map_mul,map_add,map_neg,map_ofNat,h,
    mul_zero,zero_mul,sub_zero,hv]
  linear_combination -(track y s t (pderiv 1 F))*he

theorem part_static {i : Fin 4} (h : degreeOf i F=0) : pderiv i F=0 := by
  apply MvPolynomial.ext
  intro m
  have hz : F.coeff (m+Finsupp.single i 1)=0 := by
    by_contra hn
    have hh := monomial_le_degreeOf i (mem_support_iff.mpr hn)
    simp [h] at hh
  simp [coeff_pderiv,hz]

private theorem first_two {m : Fin 4 →₀ ℕ} (h : 0<m 1) :
    ∃ a : Fin 4 →₀ ℕ, m = a + Finsupp.single 1 1 := by
  refine ⟨m-Finsupp.single 1 1,?_⟩
  ext i
  simp only [Finsupp.add_apply,Finsupp.tsub_apply,Finsupp.single_apply]
  split
  next he => subst i;omega
  omega

private theorem edge_bound (h : degreeOf 1 F≤2) : degreeOf 1 (edge F)≤1 := by
  apply degreeOf_le_iff.mpr
  intro m hm
  by_contra! hh
  obtain ⟨a,rfl⟩ := first_two (show 0<m 1 by omega)
  apply mem_support_iff.mp hm
  simp only [edge,two_mul,MvPolynomial.coeff_sub,MvPolynomial.coeff_add,coeff_mul_X,coeff_pderiv]
  by_cases hn : F.coeff (a+Finsupp.single 1 1)=0
  · rw [hn]; ring
  have hu := (monomial_le_degreeOf 1 (mem_support_iff.mpr hn)).trans h
  simp at hu hh
  rw [show a 1=1 by omega]
  push_cast;ring

theorem disc_general (F : Poly k) (i : Fin 4) :
    degreeOf i (disc F) ≤ 2*degreeOf i F := by
  unfold disc
  apply (degreeOf_sub_le ..).trans
  apply max_le
  · apply (degreeOf_pow_le ..).trans
    have := part_bound F i 1
    omega
  rw [two_mul]
  apply (degreeOf_mul_le ..).trans
  have h₀ := degreeOf_add_le i F F
  have h₁ := part_bound F i 1
  have h₂ := part_bound (pderiv 1 F) i 1
  omega

theorem disc_static (h : degreeOf 1 F≤2) : pderiv 1 (disc F)=0 := by
  have h₁ := part_bound F 1 1
  have h₂ := part_bound (pderiv 1 F) 1 1
  simp at h₁ h₂
  have h₃ := part_static (show degreeOf 1 (pderiv 1 (pderiv 1 F))=0 by omega)
  simp only [disc,pow_two,two_mul,map_sub,pderiv_mul,map_add,h₃]
  ring

theorem disc_width [CharP k 2130706433] (h : degreeOf 1 F≤2) : degreeOf 1 (disc F)=0 := by
  apply Nat.eq_zero_of_le_zero
  apply degreeOf_le_iff.mpr
  intro m hm
  by_contra! hh
  obtain ⟨a,rfl⟩ := first_two hh
  have hd := (monomial_le_degreeOf 1 hm).trans (disc_general F 1)
  simp at hd
  have hu : (a 1:Polynomial k)+1 ≠ 0 := by
    rw [← Nat.cast_succ]
    exact fun he => (by omega : ¬ 2130706433 ∣ a 1+1)
      ((CharP.cast_eq_zero_iff (Polynomial k) 2130706433 _).mp he)
  exact mul_ne_zero (mem_support_iff.mp hm) hu (by rw [←coeff_pderiv,disc_static h];rfl)

theorem drive_bound (h : degreeOf 1 F ≤ 2) (i : Fin 4) :
    degreeOf i (drive F) ≤ if i=1 then 3 else 2*degreeOf i F := by
  rw [drive,degreeOf_neg]
  apply (degreeOf_add_le ..).trans
  have hx := dx_bound F i
  have hp := part_bound F i 1
  have hy := part_bound F i 0
  apply max_le
  · apply (degreeOf_mul_le ..).trans
    split
    next he => subst i;simp at hp;omega
    omega
  apply (degreeOf_mul_le ..).trans
  split
  next he => subst i;have := edge_bound h;omega
  next he =>
    have hb : degreeOf i (edge F)≤degreeOf i F := by
      rw [edge,two_mul]
      apply (degreeOf_sub_le ..).trans
      refine max_le ((degreeOf_mul_le ..).trans ?_) ((degreeOf_add_le ..).trans (by omega))
      rw [degreeOf_X]
      split <;> omega
    omega
end
end
end Aster71.Plane.Cubic.Grid.Arc
end
set_option maxHeartbeats 980000
set_option maxRecDepth 10000
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc
open MvPolynomial Module Finset Cramer
open scoped Classical
variable {k : Type} [Field k] {F P : Poly k}
  {w : Rect} {s t : k} {y : Polynomial k}
def drift (P : Poly k) := dx P + «X» 1*pderiv 0 P
def advance (F : Poly k) (n : ℕ) (P : Poly k) :=
  disc F * drift P + drive F * pderiv 1 P - C (n:Polynomial k)*drift (disc F)*P
def jet (F : Poly k) : ℕ → Poly k
  | 0 => «X» 0
  | n+1 => advance F n (jet F n)

private theorem drift_at (y : Polynomial k) (s t : k) (F : Poly k) :
    (track y s t F).derivative=track y s t (drift F) +
      y.derivative.derivative * track y s t (pderiv 1 F) := by
  have hv : track y s t («X» 1)=y.derivative := by simp [track]
  rw [chain,drift,map_add,map_mul,hv]

private theorem walk (h : track y s t F = 0) (hv : degreeOf 1 F≤2)
    (n : ℕ) (P : Poly k) :
    track y s t (advance F n P) =
      track y s t (disc F)*(track y s t P).derivative -
      (n:Polynomial k)*(track y s t (disc F)).derivative*track y s t P := by
  have hc : track y s t (C (n:Polynomial k))=(n:Polynomial k) := by simp [track]
  simp only [advance,map_add,map_sub,map_mul,hc,drift_at,disc_static hv,map_zero,
    mul_zero,add_zero,←drive_eq h]
  ring

private theorem along_power (n : ℕ) (p q : Polynomial k) :
    p * (p^n*q).derivative - (n:Polynomial k)*p.derivative*(p^n*q) =
      p^(n+1)*q.derivative := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Polynomial.derivative_mul,Polynomial.derivative_pow,Nat.succ_sub_one,pow_succ p (n+1),
      pow_succ p n,map_natCast]
    ring

theorem jet_at (h : track y s t F = 0) (hv : degreeOf 1 F≤2) (j : ℕ) :
    track y s t (jet F j) = track y s t (disc F)^j * (Polynomial.derivative^[j]) y := by
  induction j with
  | zero => simp [jet,track]
  | succ j ih =>
    rw [jet,walk h hv,ih,along_power,Function.iterate_succ_apply']

structure Level (w : Rect) (F : Poly k) : Prop where
  pos : ∀i, 0 < w i
  vel : degreeOf 1 F≤2
  rest : ∀ i, i≠1 → degreeOf i F≤w i

theorem drift_size (P : Poly k) (i : Fin 4) :
    degreeOf i (drift P) ≤ degreeOf i P + if i=1 then 1 else 0 := by
  apply (degreeOf_add_le ..).trans
  apply max_le
  · exact (dx_bound ..).trans (Nat.le_add_right ..)
  apply (degreeOf_mul_le ..).trans
  have := part_bound P i 0
  rw [degreeOf_X]
  split_ifs <;> omega

variable [CharP k 2130706433]

theorem Level.disc_size (h : Level w F) (i : Fin 4) :
    degreeOf i (disc F) ≤ 2*w i := by
  by_cases hi : i = 1
  · subst i;rw [disc_width h.vel];omega
  exact (disc_general ..).trans (Nat.mul_le_mul_left _ (h.rest i hi))

private theorem Level.advance_size (h : Level w F) (n : ℕ) (P : Poly k) (i : Fin 4) :
    degreeOf i (advance F n P) ≤ degreeOf i P + 2*w i := by
  have hw := h.pos i
  have hd := h.disc_size i
  have hh := drift_size P i
  have hh' := drift_size (disc F) i
  have hz : degreeOf i (disc F) + (if i=1 then 1 else 0) ≤ 2*w i := by
    split
    next hi => subst i;rw [disc_width h.vel];omega
    omega
  apply (degreeOf_sub_le ..).trans
  refine max_le ((degreeOf_add_le ..).trans (max_le ?_ ?_)) ?_
  · apply (degreeOf_mul_le ..).trans
    omega
  · by_cases hi : degreeOf 1 P=0
    · rw [part_static hi,mul_zero,degreeOf_zero];omega
    apply (degreeOf_mul_le ..).trans
    have hm := drive_bound h.vel i
    have he := part_bound P i 1
    split_ifs at hm he
    next ht => subst i;omega
    next ht => have := h.rest i ht;omega
  apply (degreeOf_mul_le ..).trans
  have : degreeOf i (C (n:Polynomial k)*drift (disc F)) ≤ degreeOf i (drift (disc F)) := degreeOf_C_mul_le ..
  omega

theorem Level.jet_size (h : Level w F) (n : ℕ) (i : Fin 4) :
    degreeOf i (jet F n) ≤ w i*(2*n)+1 := by
  induction n with
  | zero => rw [jet,degreeOf_X];split <;>omega
  | succ n ih =>
    rw [jet, Nat.mul_succ 2, Nat.mul_add, Nat.mul_comm _ 2]
    exact (h.advance_size ..).trans (by omega)
end Aster71.Plane.Cubic.Grid.Arc
end
