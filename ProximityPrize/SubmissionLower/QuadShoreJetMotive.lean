import Mathlib.RingTheory.Polynomial.Basic
import ProximityPrize.SubmissionLower.QuadJetAltitude
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.Tactic.LinearCombination
import ProximityPrize.SubmissionLower.QuadShoreArcJet
import ProximityPrize.SubmissionLower.QuadTensorPair
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Aster71.Plane.Jet
set_option linter.all false
open MvPolynomial Finset
open scoped Classical
variable {k : Type} [Field k] {D B L : ℕ}
set_option maxHeartbeats 1000000
abbrev total : Fin 4 → ℕ := ![1,1,1,0]
abbrev heat : Fin 4 → ℕ := ![0,1,2,0]

theorem total_eq (u : Fin 4 →₀ ℕ) : Finsupp.weight total u = u 0+u 1+u 2 := by
  rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by intro i; simp)]
  simp [total,Fin.sum_univ_succ,Nat.add_assoc]

theorem heat_eq (u : Fin 4 →₀ ℕ) : Finsupp.weight heat u = u 1+2*u 2 := by
  rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by intro i; simp)]
  simp [heat,Fin.sum_univ_succ,Nat.mul_comm]

theorem size_iff (F : Poly k) (D B L : ℕ) :
    (∀ u∈F.support,u 0+u 1+u 2≤D ∧ u 1+2*u 2≤B ∧ u 3≤L) ↔
    weightedTotalDegree total F ≤ D ∧ weightedTotalDegree heat F ≤ B ∧ degreeOf 3 F ≤ L := by
  simp only [weightedTotalDegree,degreeOf_eq_sup,Finset.sup_le_iff,total_eq,heat_eq]
  constructor
  · exact fun h => ⟨fun u hu => (h u hu).1,fun u hu => (h u hu).2.1,fun u hu => (h u hu).2.2⟩
  · exact fun h u hu => ⟨h.1 u hu,h.2.1 u hu,h.2.2 u hu⟩

theorem divide_ord {M : Type} [CommMonoidWithZero M] [IsCancelMulZero M] {p F G : M}
    (hp : Prime p) (n μ : ℕ) (hμ : ¬p^(μ+1) ∣ F) (h : p^n ∣ F*G) : p^(n-μ) ∣ G := by
  induction μ generalizing F n with
  | zero =>
    simp only [Nat.sub_zero,zero_add,pow_one] at *
    exact hp.pow_dvd_of_dvd_mul_left _ hμ h
  | succ μ ih =>
    by_cases hd : p ∣ F
    · obtain ⟨f,rfl⟩ := hd
      cases n with
      | zero => simp
      | succ n =>
        rw [pow_succ',mul_assoc,mul_dvd_mul_iff_left hp.ne_zero] at h
        rw [pow_succ',mul_dvd_mul_iff_left hp.ne_zero] at hμ
        rw [Nat.succ_sub_succ_eq_sub]
        exact ih _ hμ h
    · exact dvd_trans (pow_dvd_pow p (Nat.sub_le n _)) (hp.pow_dvd_of_dvd_mul_left _ hd h)

theorem divide_tube (α r : k) {F G : Poly k} (n μ : ℕ)
    (hμ : ¬C (Polynomial.X-Polynomial.C α)^(μ+1) ∣ tube α r F)
    (h : C (Polynomial.X-Polynomial.C α)^n ∣ tube α r (F*G)) :
    C (Polynomial.X-Polynomial.C α)^(n-μ) ∣ tube α r G := by
  rw [map_mul] at h
  exact divide_ord ((prime_C_iff _).mpr (Polynomial.prime_X_sub_C α)) n μ hμ h

theorem divide_height {F G : Poly k} (N R : ℕ) (hf : F ≠ 0)
    (h : altitude N (F*G) ≤ R) : altitude N G ≤ R-altitude N F := by
  by_cases hg : G = 0
  · simp [hg,altitude]
  rw [altitude_mul hf hg] at h
  omega

theorem altitude_pack (f : Col D B L → Polynomial k) (N R : ℕ) (hr : N*D ≤ R) :
    altitude N (pack f) ≤ R ↔ ∀ e, (f e).natDegree + N*(e.val.1.1+e.val.1.2+e.val.2.1) ≤ R := by
  rw [altitude,Finset.sup_le_iff]
  constructor
  · intro h e
    by_cases he : f e = 0
    · rw [he,Polynomial.natDegree_zero,zero_add]
      exact le_trans (Nat.mul_le_mul_left N (mem_box.mp e.property).1) hr
    have hm : key e ∈ (pack f).support := mem_support_iff.mpr (by rwa [pack_coeff])
    have he' := h (key e) hm
    rw [pack_coeff] at he'
    change (f e).natDegree + N*((indexOf (key e)).1.1+(indexOf (key e)).1.2+(indexOf (key e)).2.1) ≤ R at he'
    rwa [indexOf_key] at he'
  · intro h u hu
    have ht : indexOf u ∈ box D B L := mem_box.mpr (pack_support f u hu)
    have he := h ⟨indexOf u,ht⟩
    rw [← pack_coeff f,key_indexOf] at he
    exact he

end Aster71.Plane.Jet
end
noncomputable section
namespace Aster71.Plane.Jet.Sieve
set_option linter.all false
open MvPolynomial Finset Module
open scoped Classical
variable {k ι κ : Type} [Field k] {D B L e β : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
theorem sieve_pack (F:Poly k) (δ D B L:ℕ)
    (hd:δ≤D) (hb:e≤B) (hl:β≤L) (hf:F≠0)
    (hw:∀ u∈F.support,u 0+u 1+u 2≤δ ∧ u 1+2*u 2≤e ∧ u 3≤β) :
    ∃ H : (Col (D-δ) (B-e) (L-β)→Polynomial k) →ₗ[Polynomial k] (Col D B L→Polynomial k),
         Function.Injective H ∧ ∀ f, pack (H f) = F * pack f := by
  let H (f : Col (D-δ) (B-e) (L-β)→Polynomial k) (e : Col D B L) :=
    (F * pack f).coeff (key e)
  have E (f : Col (D-δ) (B-e) (L-β)→Polynomial k) : pack (H f) = F * pack f := by
    apply unpack_eq
    intro u hu
    obtain ⟨a,ha,b,hb',rfl⟩ := Finset.mem_add.mp (support_mul _ _ hu)
    have h₁ := hw a ha
    have h₂ := pack_support f b hb'
    simp only [Finsupp.add_apply]
    omega
  let A : (Col (D-δ) (B-e) (L-β)→Polynomial k) →ₗ[Polynomial k] (Col D B L→Polynomial k) :=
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

theorem sieve_pick {k ι : Type} [Field k] (Γ:Finset ι) (g:ι→Polynomial k) (S:ι→k)
    (F:Poly k) (δ D B L:ℕ)
    (hpack : ∃ H : (Col (D-δ) (B-e) (L-β)→Polynomial k) →ₗ[Polynomial k]
        (Col D B L→Polynomial k), Function.Injective H ∧ ∀ f, pack (H f) = F * pack f)
    (hv:∀ z∈Γ,eval ![g z,(g z).derivative,(g z).derivative.derivative,Polynomial.C (S z)] F=0) :
    ∃ Δ⊆Γ, Δ.card + Fintype.card (Col (D-δ) (B-e) (L-β)) ≤ Fintype.card (Col D B L) ∧
      ∀ f:Col D B L→Polynomial k,
      (∀ z∈Δ,eval ![g z,(g z).derivative,(g z).derivative.derivative,Polynomial.C (S z)] (pack f)=0) →
      ∀ z∈Γ,eval ![g z,(g z).derivative,(g z).derivative.derivative,Polynomial.C (S z)] (pack f)=0 := by
  obtain ⟨M,hm,hp⟩ := hpack
  let v (z : ι) := ![g z,(g z).derivative,(g z).derivative.derivative,Polynomial.C (S z)]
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
theorem sieve_divide {F G : Poly k} {δ : ℕ} (hf : F ≠ 0)
    (hδ : weightedTotalDegree total F=δ)
    (hV : weightedTotalDegree heat F=e) (hT : degreeOf 3 F=β)
    (hp : ∀ u∈(F*G).support,u 0+u 1+u 2≤D ∧ u 1+2*u 2≤B ∧ u 3≤L) :
    ∀ u∈G.support,u 0+u 1+u 2≤D-δ ∧ u 1+2*u 2≤B-e ∧ u 3≤L-β := by
  by_cases hg : G = 0
  · simp [hg]
  rw [size_iff] at hp ⊢
  rw [weight_mul _ hf hg,weight_mul _ hf hg,
    degreeOf_mul_eq hf hg,hδ,hV,hT] at hp
  omega
private theorem sieve_via {M M' V : Type} [AddCommGroup M] [AddCommGroup M']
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

theorem sieve_kernel {V : Type} [AddCommGroup V] [Module k V]
    {I : Finset κ} {site value : κ→k} {μ : κ→ℕ}
    {δ N R : ℕ} {n : κ → ℕ} {F : Poly k}
    (hd:δ≤D) (hb:e≤B) (hl:β≤L) (hf:F≠0)
    (hδ : weightedTotalDegree total F=δ)
    (hV : weightedTotalDegree heat F=e) (hT : degreeOf 3 F=β)
    (hμ : ∀ i∈I, ¬C (px-pc (site i))^(μ i+1) ∣ tube (site i) (value i) F)
    (hr : N*D+altitude N F ≤ R)
    {U : Submodule k (Col D B L→Polynomial k)}
    {U' : Submodule k (Col (D-δ) (B-e) (L-β)→Polynomial k)} [Module.Finite k U']
    (hu : ∀ f∈U, (∀ e, (f e).natDegree + N*(e.val.1.1+e.val.1.2+e.val.2.1) ≤ R) ∧
          ∀ i∈I,C (px-pc (site i))^(n i) ∣ tube (site i) (value i) (pack f))
    (hu' : ∀ f, f ∈ U' ↔ (∀ e,(f e).natDegree + N*(e.val.1.1+e.val.1.2+e.val.2.1) ≤ R-altitude N F) ∧
          ∀ i∈I,C (px-pc (site i))^(n i-μ i) ∣ tube (site i) (value i) (pack f))
    (E : U →ₗ[k] V) (hv : ∀ f:U, E f = 0 → F ∣ pack f.val) :
    finrank k (LinearMap.ker E) ≤ finrank k U' := by
  have hw := (size_iff F δ e β).mpr ⟨hδ.le,hV.le,hT.le⟩
  obtain ⟨H,_,hH⟩ := sieve_pack F δ D B L hd hb hl hf hw
  apply sieve_via E (H.restrictScalars k)
  intro f he
  obtain ⟨G,hg⟩ := hv f he
  have hs := pack_support f.val
  rw [hg] at hs
  have eq := unpack_eq G (sieve_divide hf hδ hV hT hs)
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

end Aster71.Plane.Jet.Sieve
end
noncomputable section
namespace Aster71.Plane.Jet
section
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open MvPolynomial Finset Module
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
namespace Sieve
variable {k ι κ : Type} [Field k] {D B L e δ β : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X

variable {Γ : Finset ι} {g : ι → Polynomial k} {S : ι → k}
  {I : Finset κ} {site value : κ → k} {F : Poly k} {μ : κ → ℕ}
  {N R A n p r : ℕ}

def see (g : ι → Polynomial k) (S : ι → k) (G : Poly k) (z : ι) :=
  eval ![g z,(g z).derivative,(g z).derivative.derivative,pc (S z)] G

def limited (D B L : ℕ) (G : Poly k) : Prop :=
  ∀ u∈G.support, u 0+u 1+u 2≤D ∧ u 1+2*u 2≤B ∧ u 3≤L

def Cuts (Γ : Finset ι) (g : ι → Polynomial k) (S : ι → k)
    (F : Poly k) (D B L : ℕ) :=
  ∀ G : Poly k, limited D B L G → (∀ z∈Γ,see g S G z=0) → F ∣ G

structure Data (Γ : Finset ι) (g : ι → Polynomial k) (S : ι → k)
    (I : Finset κ) (site value : κ → k) (F : Poly k) (δ e β N : ℕ) (μ : κ → ℕ) : Prop where
  ne : F≠0
  weight : weightedTotalDegree total F=δ
  velocity : weightedTotalDegree heat F=e
  snd : degreeOf 3 F=β
  lower : ∀ i∈I, C (px-pc (site i))^(μ i) ∣ tube (site i) (value i) F
  upper : ∀ i∈I, ¬C (px-pc (site i))^(μ i+1) ∣ tube (site i) (value i) F
  inj : Set.InjOn site ↑I
  height : ∀ z∈Γ,(g z).natDegree≤N
  zero : ∀ z∈Γ,see g S F z=0

theorem Data.size (h : Data Γ g S I site value F δ e β N μ) : limited δ e β F :=
  (size_iff F δ e β).mpr ⟨h.weight.le,h.velocity.le,h.snd.le⟩

structure Room (δ e β D B L : ℕ) : Prop where
  d : δ≤D
  b : e≤B
  l : β≤L
  inner : B-e≤D-δ
  outer : B≤D

theorem Room.up (h : Room δ e β D B L) (p : ℕ) : Room δ e β (D+p) B L :=
  ⟨h.d.trans (Nat.le_add_right ..),h.b,h.l,h.inner.trans
    (Nat.sub_le_sub_right (Nat.le_add_right ..) _),h.outer.trans (Nat.le_add_right ..)⟩

theorem Cuts.down (h : Cuts Γ g S F (D+p) B L) : Cuts Γ g S F D B L := by
  intro G hG
  exact h G (fun u hu => ⟨(hG u hu).1.trans (Nat.le_add_right ..),(hG u hu).2⟩)

def Fits (I : Finset κ) (site value : κ → k) (N R D B L n : ℕ) (G : Poly k) :=
  limited D B L G ∧ altitude N G≤R ∧
  ∀ i∈I,C (px-pc (site i))^n ∣ tube (site i) (value i) G

abbrev Space (Γ : Finset ι) (k : Type) [Field k] := Submodule k (↥Γ → Polynomial k)

def Represents (g : ι → Polynomial k) (S : ι → k)
    (I : Finset κ) (site value : κ → k) (N R D B L n : ℕ) (U : Space Γ k) :=
  ∀ f, f∈U ↔ ∃ G : Poly k, Fits I site value N R D B L n G ∧
    ∀ z:↥Γ,f z=see g S G z.val

def gap (δ e β D B L : ℕ) := cells D B L - cells (D-δ) (B-e) (L-β)

theorem Data.picked (h : Data Γ g S I site value F δ e β N μ) (w : Room δ e β D B L) :
    ∃ Δ ⊆ Γ, Δ.card ≤ gap δ e β D B L ∧ cells (D-δ) (B-e) (L-β) ≤ cells D B L ∧
      ∀ G : Poly k, limited D B L G → (∀ z∈Δ,see g S G z=0) → ∀ z∈Γ,see g S G z=0 := by
  obtain ⟨Δ,hΔ,hc,hv⟩ := sieve_pick Γ g S F δ D B L
    (sieve_pack F δ D B L w.d w.b w.l h.ne h.size) h.zero
  change Δ.card + cells (D-δ) (B-e) (L-β) ≤ cells D B L at hc
  refine ⟨Δ,hΔ,by unfold gap;omega,by omega,?_⟩
  intro G hG hg
  specialize hv (fun z => G.coeff (key z))
  rw [unpack_eq G hG] at hv
  exact hv hg

theorem altitude_product {G H : Poly k} (hg : altitude N G≤R) (hh : altitude N H≤r) :
    altitude N (G*H) ≤ R+r := by
  by_cases h₁ : G=0
  · simp [h₁,altitude]
  by_cases h₂ : H=0
  · simp [h₂,altitude]
  rw [altitude_mul h₁ h₂]
  exact Nat.add_le_add hg hh


end Sieve
end
section
set_option linter.all false
open MvPolynomial Finset Sieve
open scoped Classical
variable {k:Type} [Field k] {P Q F G:Poly k} {D B L d b l n:ℕ}
set_option maxHeartbeats 1300000
set_option maxRecDepth 14000
theorem linear_parts (h:limited d b l G) (hw:degreeOf 2 G=1) :
    ∃ P Q:Poly k,G=P+Q*«X» 2 ∧ Low P d b l ∧ Low Q d (b-2) l ∧ Q≠0 := by
  let p (u:Fin 4→₀ℕ) := if u 2=0 then baseTerm (G.coeff u) u else 0
  let q (u:Fin 4→₀ℕ) := if u 2=1 then baseTerm (G.coeff u) u else 0
  let A:=∑ u∈G.support,p u
  let C₀:=∑ u∈G.support,q u
  have ha:Low A d b l := by
    apply low_sum
    intro u hu
    specialize h u hu
    dsimp only [p]
    split
    · exact (baseTerm_low _ _).more (by omega) (by omega) h.2.2
    · exact low_zero
  have hc:Low C₀ d (b-2) l := by
    apply low_sum
    intro u hu
    specialize h u hu
    dsimp only [q]
    split
    · exact (baseTerm_low _ _).more (by omega) (by omega) h.2.2
    · exact low_zero
  have hG:G=A+C₀*«X» 2 := by
    unfold A C₀
    rw [Finset.sum_mul,←Finset.sum_add_distrib]
    conv_lhs => rw [G.as_sum]
    apply Finset.sum_congr rfl
    intro u hu
    have he:u 2≤1 := (degreeOf_le_iff.mp hw.le) _ hu
    rw [baseTerm_eq]
    rcases (by omega:u 2=0 ∨ u 2=1) with ho|ho <;> simp [p,q,ho]
  refine ⟨A,C₀,hG,ha,hc,?_⟩
  intro he
  rw [hG,he,zero_mul,add_zero,ha.free] at hw
  contradiction

def replace (P Q F:Poly k) (n:ℕ) : Poly k :=
  ∑ u∈F.support,baseTerm (F.coeff u) u * (-P)^u 2 * Q^(n-u 2)

theorem replace_low (hp:Low P d b 2) (hq:Low Q d (b-2) 2) (hb:2≤b)
    (hf:limited D B L F) :
    Low (replace P Q F (B/2)) (D+(B/2)*d) (B+B/2*(b-2)) (L+2*(B/2)) := by
  apply low_sum
  intro u hu
  obtain ⟨hu₀,hu₁,hu₂⟩:=hf u hu
  have hn:u 2 ≤ B/2 := by omega
  apply (((baseTerm_low (F.coeff u) u).mul (hp.neg.pow (u 2))).mul
    (hq.pow (B/2-u 2))).more
  · rw [Nat.mul_sub,Nat.mul_comm _ d]
    have := Nat.mul_le_mul_left d hn
    omega
  · rw [Nat.mul_sub,show b*u 2=(b-2)*u 2+2*u 2 by rw [←Nat.add_mul,Nat.sub_add_cancel hb],
      Nat.mul_comm (B/2)]
    have := Nat.mul_le_mul_left (b-2) hn
    omega
  · omega

theorem replace_dvd (hg:G=P+Q*«X» 2) (hf:limited D B L F) :
    G∣Q^(B/2)*F-replace P Q F (B/2) := by
  unfold replace
  conv_rhs => lhs;rhs;rw [F.as_sum]
  rw [Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro u hu
  have hn:u 2≤B/2 := by have := (hf _ hu).2.1;omega
  have hw:G∣Q*«X» 2-(-P) := by rw [sub_neg_eq_add,add_comm,←hg]
  have hd:=sub_dvd_pow_sub_pow (Q*«X» 2) (-P) (u 2)
  have ha:=dvd_mul_of_dvd_right (hw.trans hd) (baseTerm (F.coeff u) u * Q^(B/2-u 2))
  rw [baseTerm_eq]
  convert ha using 1
  rw [show Q^(B/2)=Q^(B/2-u 2)*Q^(u 2) by rw [←pow_add,Nat.sub_add_cancel hn]]
  ring

end
end Aster71.Plane.Jet
end
noncomputable section
namespace Aster71.Plane.Jet.Sieve
set_option linter.all false
open MvPolynomial Finset
open scoped Classical
variable {k ι:Type} [Field k] {G:Poly k} {D B L d e:ℕ}
variable {g:ι→Polynomial k} {S:ι→k} {Γ:Finset ι}
set_option maxHeartbeats 1300000
set_option maxRecDepth 14000
theorem cuts_low (hp:Prime G) (hw:degreeOf 2 G=1) (hb:2≤e)
    (hd:weightedTotalDegree total G≤d) (he:weightedTotalDegree heat G≤e)
    (hs:degreeOf 3 G≤2) (hz:∀ z∈Γ,see g S G z=0)
    (hvan:∀ F:Poly k, Low F (D+B/2*d) (B+B/2*(e-2)) (L+2*(B/2)) →
      (∀ z∈Γ,see g S F z=0) → F=0) : Cuts Γ g S G D B L := by
  obtain ⟨P,Q,hG,hP,hQ,hn⟩:=linear_parts ((size_iff G d e 2).mpr ⟨hd,he,hs⟩) hw
  have hnq:¬G∣Q := by
    rintro ⟨«Z»,hZ⟩
    have ht:«Z»≠0 := fun h => hn (by rw [hZ,h,mul_zero])
    have := hQ.free
    rw [hZ,degreeOf_mul_eq hp.ne_zero ht,hw] at this
    omega
  intro F hF hf
  have hr:=replace_dvd hG hF
  have hz':replace P Q F (B/2)=0 := by
    apply hvan _ (replace_low hP hQ hb hF)
    intro z h
    have hv:=map_dvd (eval ![g z,(g z).derivative,(g z).derivative.derivative,Polynomial.C (S z)]) hr
    specialize hz z h
    specialize hf z h
    unfold see at *
    rwa [hz,zero_dvd_iff,map_sub,map_mul,hf,mul_zero,zero_sub,neg_eq_zero] at hv
  rw [hz',sub_zero] at hr
  exact (hp.dvd_or_dvd hr).resolve_left fun h => hnq (hp.dvd_of_dvd_pow h)

end Aster71.Plane.Jet.Sieve
end
noncomputable section
namespace Aster71.Plane.Jet
open Polynomial Finset Module
set_option maxHeartbeats 800000
private theorem bounded_crt {k J : Type} [Field k] [Fintype J]
    (site : J → k) (hs : Function.Injective site) (n : ℕ) (g : J → (Polynomial k)) :
    ∃ f : (Polynomial k), f.natDegree ≤ Fintype.card J*n ∧
      ∀ i, («X»-C (site i))^n ∣ f-g i := by
  classical
  let B (i : J) := («X»-C (site i))^n
  let D := ∏ i, B i
  let A (i : J) : Ideal (Polynomial k) := Ideal.span {B i}
  have hB (i : J) : (B i).Monic := (monic_X_sub_C _).pow _
  have hD : D.Monic := monic_prod_of_monic univ B fun i _ => hB i
  have hdeg : D.natDegree = Fintype.card J*n := by
    unfold D
    rw [natDegree_prod_of_monic univ B fun i _ => hB i]
    simp [B,natDegree_pow]
  have hA : Pairwise (Function.onFun IsCoprime A) := by
    intro i j hij
    apply (Ideal.isCoprime_span_singleton_iff _ _).mpr
    exact (pairwise_coprime_X_sub_C hs hij).pow
  obtain ⟨a,ha⟩ := Ideal.exists_forall_sub_mem_ideal hA g
  refine ⟨a %ₘ D,?_,fun i => ?_⟩
  · apply natDegree_le_iff_degree_le.mpr
    rw [← hdeg,← degree_eq_natDegree hD.ne_zero]
    exact (degree_modByMonic_lt a hD).le
  · have hi : B i ∣ a-g i := Ideal.mem_span_singleton.mp (ha i)
    have hd : B i ∣ D := dvd_prod_of_mem B (mem_univ i)
    have ht := dvd_add (hd.trans (dvd_modByMonic_sub a D)) hi
    rwa [sub_add_sub_cancel] at ht

private theorem transform_dvd {k E : Type} [Field k]
    (T : (E → (Polynomial k)) ≃ₗ[(Polynomial k)] (E → (Polynomial k))) {d : (Polynomial k)} {f g : E → (Polynomial k)}
    (h : ∀ e, d ∣ f e-g e) : ∀ e, d ∣ T f e-T g e := by
  choose v hv using h
  have ht : f-g = d • v := funext hv
  have he := congrArg T ht
  rw [map_sub,map_smul] at he
  exact fun e => ⟨T v e,congrFun he e⟩

private theorem mem_weighted_degree {k : Type} [Field k] {R w : ℕ} (hw : w ≤ R)
    {f : (Polynomial k)} : f ∈ degreeLT k (R+1-w) ↔ f.natDegree+w ≤ R := by
  rw [mem_degreeLT]
  by_cases hz : f = 0
  · simp [hz,hw]
  rw [← natDegree_lt_iff_degree_lt hz]
  omega

private def residueMap {k : Type} [Field k] {n : ℕ} (d : (Polynomial k))
    (hm : d.Monic) (hd : d.degree = n) : (Polynomial k) →ₗ[k] degreeLT k n :=
  (modByMonicHom d).codRestrict _ fun f =>
    mem_degreeLT.mpr ((degree_modByMonic_lt f hm).trans_le hd.le)

/-- At distinct sites, the twisted residue conditions have independent
codimensions once every column contains low-degree CRT representatives. -/
theorem dim_crt {k E ι : Type} [Field k] [Fintype E] (I : Finset ι)
    (site : ι → k) (hs : Set.InjOn site ↑I) (w : E → ℕ) (q : ι → E → ℕ)
    (T : ι → ((E → (Polynomial k)) ≃ₗ[(Polynomial k)] (E → (Polynomial k)))) (n R : ℕ)
    (hq : ∀ i ∈ I, ∀ e, q i e ≤ n) (hr : ∀ e, w e+I.card*n ≤ R) :
    ∃ U : Submodule k (E → (Polynomial k)), Module.Finite k U ∧
      (∀ f, f ∈ U ↔ (∀ e, (f e).natDegree+w e ≤ R) ∧
        ∀ i ∈ I, ∀ e, («X»-C (site i))^(q i e) ∣ T i f e) ∧
      finrank k U + (∑ e,w e) + (∑ i ∈ I,∑ e,q i e) = Fintype.card E*(R+1) := by
  classical
  let V := ∀ e : E, degreeLT k (R+1-w e)
  let W := ∀ (i : I) (e : E), degreeLT k (q i e)
  let inc : V →ₗ[k] (E → (Polynomial k)) :=
    LinearMap.pi fun e => (degreeLT k (R+1-w e)).subtype.comp (LinearMap.proj e)
  have hinj : Function.Injective inc := fun x y h =>
    funext fun e => Subtype.ext (congrFun h e)
  let d (i : I) (e : E) := («X»-C (site i))^(q i e)
  have hm (i : I) (e : E) : (d i e).Monic := (monic_X_sub_C _).pow _
  have hd (i : I) (e : E) : (d i e).degree = q i e := by
    rw [degree_eq_natDegree (hm i e).ne_zero]
    simp [d,natDegree_pow]
  let L : V →ₗ[k] W := LinearMap.pi fun i : I => LinearMap.pi fun e : E =>
    (residueMap (d i e) (hm i e) (hd i e)).comp
      ((LinearMap.proj e).comp (((T i).toLinearMap.restrictScalars k).comp inc))
  have hL (f : V) (i : I) (e : E) :
      (L f i e : (Polynomial k)) = T i (inc f) e %ₘ d i e := rfl
  have hker (f : V) : f ∈ L.ker ↔ ∀ (i : I) (e : E), d i e ∣ T i (inc f) e := by
    rw [LinearMap.mem_ker]
    constructor
    · intro h i e
      apply (modByMonic_eq_zero_iff_dvd (hm i e)).mp
      rw [← hL,h]
      rfl
    · intro h
      funext i e
      apply Subtype.ext
      rw [hL]
      exact (modByMonic_eq_zero_iff_dvd (hm i e)).mpr (h i e)
  have hsurj : Function.Surjective L := by
    intro r
    let g (i : I) := (T i).symm fun e => (r i e : (Polynomial k))
    have hsites : Function.Injective (fun i : I => site i) :=
      fun i j h => Subtype.ext (hs i.property j.property h)
    choose f hf₀ hf₁ using fun e : E => bounded_crt (fun i : I => site i) hsites n (fun i => g i e)
    let x : V := fun e => ⟨f e, (mem_weighted_degree (by have := hr e; omega)).mpr (by
      have hh := hf₀ e
      rw [Fintype.card_coe] at hh
      have := hr e
      omega)⟩
    refine ⟨x,?_⟩
    funext i e
    apply Subtype.ext
    rw [hL]
    have h₁ : («X»-C (site i))^n ∣ T i (inc x) e-T i (g i) e :=
      transform_dvd (T i) (fun j => hf₁ j i) e
    have h₂ : d i e ∣ T i (inc x) e-(r i e : (Polynomial k)) := by
      have hg : T i (g i) e = (r i e : (Polynomial k)) := congrFun ((T i).apply_symm_apply _) e
      rw [hg] at h₁
      exact (pow_dvd_pow _ (hq i i.property e)).trans h₁
    rw [modByMonic_eq_of_dvd_sub (hm i e) h₂]
    apply (modByMonic_eq_self_iff (hm i e)).mpr
    rw [hd]
    exact mem_degreeLT.mp (r i e).property
  let U := L.ker.map inc
  let eq : L.ker ≃ₗ[k] U := Submodule.equivMapOfInjective inc hinj L.ker
  have hfinite : Module.Finite k U := Module.Finite.of_surjective eq.toLinearMap eq.surjective
  have hw (e : E) : w e ≤ R := (Nat.le_add_right _ _).trans (hr e)
  refine ⟨U,hfinite,?_,?_⟩
  · intro f
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨fun e => (mem_weighted_degree (hw e)).mp (x e).property,
        fun i hi e => (hker x).mp hx ⟨i,hi⟩ e⟩
    · rintro ⟨hb,hz⟩
      let x : V := fun e => ⟨f e,(mem_weighted_degree (hw e)).mpr (hb e)⟩
      exact ⟨x,(hker x).mpr fun i e => hz i i.property e,rfl⟩
  · have hdim (m : ℕ) : finrank k (degreeLT k m) = m := by
      simpa using Module.finrank_eq_card_basis (degreeLT.basis k m)
    have hV : finrank k V + ∑ e,w e = Fintype.card E*(R+1) := by
      have ht (e : E) : R+1-w e+w e = R+1 := by have := hw e; omega
      unfold V
      rw [Module.finrank_pi_fintype,← sum_add_distrib]
      simp only [hdim,ht,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id]
    have hW : finrank k W = ∑ i ∈ I,∑ e,q i e := by
      unfold W
      rw [Module.finrank_pi_fintype]
      simp_rw [Module.finrank_pi_fintype,hdim]
      exact Finset.sum_attach I (fun i => ∑ e, q i e)
    have ht := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsurj,finrank_top,hW,eq.finrank_eq] at ht
    omega

end Aster71.Plane.Jet
end
noncomputable section
namespace Aster71.Plane.Jet.Step
set_option linter.all false
open MvPolynomial Finset
open scoped Classical
variable {k:Type} [Field k] {P Q R S:Poly k} {d b l r e c m s:ℕ}
set_option maxHeartbeats 1600000
set_option maxRecDepth 15000
def Bound (P:Poly k) (d b l r:ℕ) : Prop :=
  ∀ u∈P.support, u 0+u 1+u 2≤d ∧ u 1+2*u 2≤b ∧ u 3≤l ∧ 2*u 0+u 1<r

theorem Bound.more (h:Bound P d b l r) (h₁:d≤e) (h₂:b≤c) (h₃:l≤m) (h₄:r≤s) :
    Bound P e c m s := by
  intro u hu
  specialize h u hu
  omega

theorem Bound.add (h:Bound P d b l r) (g:Bound Q d b l r) : Bound (P+Q) d b l r := by
  intro u hu
  exact (mem_union.mp (support_add hu)).elim (h u) (g u)

theorem Bound.sub (h:Bound P d b l r) (g:Bound Q d b l r) : Bound (P-Q) d b l r := by
  intro u hu
  exact (mem_union.mp (support_sub _ _ _ hu)).elim (h u) (g u)

theorem Bound.mul {t:ℕ} (h:Bound P d b l r) (g:Bound Q e c m s) (ht:r+s≤t+1) :
    Bound (P*Q) (d+e) (b+c) (l+m) t := by
  intro u hu
  obtain ⟨i,hi,j,hj,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hu)
  specialize h i hi
  specialize g j hj
  simp only [Finsupp.add_apply]
  omega

structure Stamp (P Q:Poly k) (d b l r:ℕ) : Prop where
  top : Bound Q d b l (r+1)
  low : Bound (P-Q) d b l r

theorem Stamp.all (h:Stamp P Q d b l r) : Bound P d b l (r+1) := by
  have hh := (h.low.more le_rfl le_rfl le_rfl (Nat.le_succ r)).add h.top
  rwa [sub_add_cancel] at hh

theorem Stamp.mul (h:Stamp P Q d b l r) (g:Stamp R S e c m s) :
    Stamp (P*R) (Q*S) (d+e) (b+c) (l+m) (r+s) := by
  refine ⟨h.top.mul g.top (by omega),?_⟩
  rw [show P*R-Q*S=(P-Q)*R+Q*(R-S) by ring]
  exact (h.low.mul g.all (by omega)).add (h.top.mul g.low (by omega))

theorem Stamp.pow (h:Stamp P Q d b l r) (i:ℕ) :
    Stamp (P^i) (Q^i) (d*i) (b*i) (l*i) (r*i) := by
  induction i with
  | zero =>
    simp only [pow_zero,Nat.mul_zero]
    constructor
    · intro u hu
      simp at hu
      subst u
      simp
    · intro u hu
      simp at hu
  | succ i ih =>
    simp only [pow_succ,Nat.mul_succ]
    exact ih.mul h

theorem Bound.stamp (h:Bound P d b l (r+1)) : Stamp P P d b l r := by
  refine ⟨h,?_⟩
  intro u hu
  simp at hu

theorem Stamp.sub (h:Stamp P Q d b l r) (g:Bound R d b l r) :
    Stamp (P-R) Q d b l r := by
  refine ⟨h.top,?_⟩
  rw [sub_right_comm]
  exact h.low.sub g

theorem Stamp.add (h:Stamp P Q d b l r) (g:Bound R d b l r) :
    Stamp (P+R) Q d b l r := by
  refine ⟨h.top,?_⟩
  rw [add_sub_right_comm]
  exact h.low.add g

theorem constant (a:Polynomial k) : Bound (C a : Poly k) 0 0 0 1 := by
  intro u hu
  rw [support_C] at hu
  split at hu
  · simp at hu
  · simp at hu
    subst u
    simp

theorem x₀ : Bound («X» 0:Poly k) 1 0 0 3 := by
  intro u hu
  rw [support_X,mem_singleton] at hu
  subst u
  simp [Finsupp.single_apply]

theorem x₁ : Bound («X» 1:Poly k) 1 1 0 2 := by
  intro u hu
  rw [support_X,mem_singleton] at hu
  subst u
  simp [Finsupp.single_apply]

theorem x₂ : Bound («X» 2:Poly k) 1 2 0 1 := by
  intro u hu
  rw [support_X,mem_singleton] at hu
  subst u
  simp [Finsupp.single_apply]

theorem x₃ : Bound («X» 3:Poly k) 0 0 1 1 := by
  intro u hu
  rw [support_X,mem_singleton] at hu
  subst u
  simp [Finsupp.single_apply]

end Aster71.Plane.Jet.Step
end
noncomputable section
namespace Aster71.Plane.Jet
set_option linter.all false
open MvPolynomial Finset Step
open scoped Classical
variable {k:Type} [Field k] {D B L:ℕ}
local notation "pc" => Polynomial.C
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
def shift (r:Polynomial k) : Poly k := «X» 0 - C r
def mild (r t:Polynomial k) : Poly k := shift r - C t*«X» 1
def strong (r t:Polynomial k) : Poly k := mild r t + C (t^2 * pc ((2:k)⁻¹))*«X» 2
def mixed (r t:Polynomial k) : Poly k :=
  shift r*«X» 1 + C (t * pc ((2:k)⁻¹))*(shift r*«X» 2) - C t*(«X» 1*«X» 1)

theorem shift_stamp (r:Polynomial k) : Stamp (shift r) («X» 0) 1 0 0 2 :=
  x₀.stamp.sub ((constant r).more Dp le_rfl le_rfl Dp)

theorem mild_stamp (r t:Polynomial k) : Stamp (mild r t) («X» 0) 1 1 0 2 := by
  have a:=shift_stamp r
  have b:Stamp (shift r) («X» 0) 1 1 0 2 :=
    ⟨a.top.more le_rfl Dp le_rfl le_rfl,a.low.more le_rfl Dp le_rfl le_rfl⟩
  exact b.sub ((constant t).mul x₁ Dp)

theorem strong_stamp (r t:Polynomial k) : Stamp (strong r t) («X» 0) 1 2 0 2 := by
  have a:=mild_stamp r t
  have b:Stamp (mild r t) («X» 0) 1 2 0 2 :=
    ⟨a.top.more le_rfl Dp le_rfl le_rfl,a.low.more le_rfl Dp le_rfl le_rfl⟩
  exact b.add ((constant _).mul x₂ Dp)

theorem mixed_stamp (r t:Polynomial k) : Stamp (mixed r t) («X» 0*«X» 1) 2 2 0 3 := by
  have a:Stamp (shift r*«X» 1) («X» 0*«X» 1) 2 1 0 3 := (shift_stamp r).mul x₁.stamp
  have b:Stamp (shift r*«X» 1) («X» 0*«X» 1) 2 2 0 3 :=
    ⟨a.top.more le_rfl Dp le_rfl le_rfl,a.low.more le_rfl Dp le_rfl le_rfl⟩
  exact (b.add ((constant _).mul ((shift_stamp r).all.mul (t:=3) x₂ Dp) Dp)).sub
    ((constant _).mul (x₁.mul (t:=3) x₁ Dp) Dp)

def high (B:ℕ) (u:Index) := rise B u/2 - pairs B u
def odd (B:ℕ) (u:Index) := rise B u%2
def rest (B:ℕ) (u:Index) := u.1.1-pairs B u-high B u-odd B u
def speed (B:ℕ) (u:Index) := u.1.2-pairs B u
def charge (B:ℕ) (u:Index) := 2*pairs B u+2*high B u+odd B u+speed B u+2*u.2.1

theorem parts (u:Index) (B:ℕ) :
    pairs B u + high B u + odd B u + rest B u = u.1.1 ∧
    pairs B u + speed B u = u.1.2 ∧
    2*pairs B u + 2*high B u + odd B u = rise B u := by
  simp only [rest,high,odd,speed,pairs,rise]
  omega

theorem charge_le {u:Index} (h:u∈box D B L) : charge B u≤B := by
  have hv:=mem_box.mp h
  simp only [charge,high,odd,speed,pairs,rise]
  omega

def adapted (B:ℕ) (r t:Polynomial k) (u:Index) : Poly k :=
  (mixed r t)^pairs B u * (strong r t)^high B u * (mild r t)^odd B u *
  (shift r)^rest B u * («X» 1)^speed B u * («X» 2)^u.2.1 * («X» 3)^u.2.2

theorem adapted_stamp (B:ℕ) (r t:Polynomial k) (u:Index) :
    Stamp (adapted B r t u) (mon u) (main u) (charge B u) u.2.2 (2*u.1.1+u.1.2) := by
  have h:=(((((((mixed_stamp r t).pow (pairs B u)).mul ((strong_stamp r t).pow (high B u))).mul
    ((mild_stamp r t).pow (odd B u))).mul ((shift_stamp r).pow (rest B u))).mul
    (x₁.stamp.pow (speed B u))).mul (x₂.stamp.pow u.2.1)).mul (x₃.stamp.pow u.2.2)
  obtain ⟨he,hs,hv⟩:=parts u B
  have eq: («X» 0*«X» 1:Poly k)^pairs B u * «X» 0^high B u * «X» 0^odd B u * «X» 0^rest B u *
      «X» 1^speed B u * «X» 2^u.2.1 * «X» 3^u.2.2=mon u := by
    rw [mon,←he,←hs]
    simp only [mul_pow,pow_add]
    ring
  rw [eq] at h
  simp only [Nat.one_mul,Nat.zero_mul,Nat.add_zero,Nat.zero_add] at h
  convert h using 1 <;> first | rfl | (simp only [main,charge]; omega) | omega

end Aster71.Plane.Jet
end
set_option linter.all false
noncomputable section
namespace Aster71.Plane.Jet
section
open MvPolynomial Finset Step
open scoped Classical
variable {k:Type} [Field k] {D B L:ℕ}
set_option maxHeartbeats 1600000
set_option maxRecDepth 15000
def space (D B L:ℕ) (r t:Polynomial k) : Submodule (Polynomial k) (Poly k) :=
  Submodule.span _ (Set.range fun e:Col D B L => adapted B r t e.val)

theorem adapted_init (B:ℕ) (u:Index) : adapted B (0:Polynomial k) 0 u=mon u := by
  obtain ⟨he,hs,_⟩:=parts u B
  rw [adapted,mon,←he,←hs]
  simp only [mixed,strong,mild,shift,map_zero,sub_zero,zero_mul,zero_pow (by decide : 2≠0),
    add_zero,mul_pow,pow_add]
  ring

private theorem member (r t:Polynomial k) (u:Index) (h:u∈box D B L) :
    adapted B r t u∈space D B L r t :=
  Submodule.subset_span ⟨⟨u,h⟩,rfl⟩

private theorem from_terms (r t:Polynomial k) {P:Poly k} {n:ℕ} (h:Bound P D B L n)
    (hm:∀ u:Index,u∈box D B L → 2*u.1.1+u.1.2<n → mon u∈space D B L r t) :
    P∈space D B L r t := by
  rw [P.as_sum]
  apply Submodule.sum_mem
  intro i hi
  obtain ⟨hd,hb,hl,hm'⟩:=h i hi
  have hv:=hm ((i 0,i 1),i 2,i 3) (mem_box.mpr ⟨hd,hb,hl⟩) hm'
  have hw:=(space D B L r t).smul_mem (P.coeff i) hv
  simpa only [monomial_eq,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Fin.prod_univ_four,
    mon,smul_eq_C_mul] using hw

private theorem from_bound (r t:Polynomial k) (n:ℕ) {P:Poly k} (h:Bound P D B L n) :
    P∈space D B L r t := by
  induction n using Nat.strong_induction_on generalizing P with
  | ind n ih =>
    refine from_terms r t h ?_
    intro u hu hw
    obtain ⟨hd,hb,hl⟩:=mem_box.mp hu
    have h₁:(adapted B r t u-mon u)∈space D B L r t :=
      ih _ hw ((adapted_stamp B r t u).low.more hd (charge_le hu) hl le_rfl)
    simpa using (space D B L r t).sub_mem (member r t _ hu) h₁

private theorem space_all (D B L:ℕ) (r t r' t':Polynomial k) :
    space D B L r t≤space D B L r' t' := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨u,hu⟩,rfl⟩
  obtain ⟨hd,hb,hl⟩:=mem_box.mp hu
  exact from_bound r' t' _ ((adapted_stamp B r t u).all.more hd (charge_le hu) hl le_rfl)

theorem space_eq (D B L:ℕ) (r t:Polynomial k) :
    space D B L r t=space D B L 0 0 :=
  le_antisymm (space_all ..) (space_all ..)

end
section
open MvPolynomial Finset
open scoped Classical
section
variable {k:Type} [Field k] {D B L:ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
def normal (B:ℕ) (t:Polynomial k) (u:Index) : Poly k :=
  let c := C (pc ((2:k)⁻¹))
  let f := -c*«X» 2+C t*«X» 0
  let g := «X» 1+C t*f
  let p := «X» 0*«X» 1 - c^2*(«X» 2)^2 + C t*c*«X» 0*«X» 2
  p^pairs B u * («X» 0)^high B u * f^odd B u * g^rest B u *
    («X» 1)^speed B u * («X» 2)^u.2.1 * («X» 3)^u.2.2

theorem tube_atom (α r:k) (B:ℕ) (u:Index) :
    tube α r (adapted B (pc r) (px-pc α) u) =
      C (px-pc α)^wt B u * normal B (px-pc α) u := by
  let t := px-pc α
  let c : Poly k := C (pc ((2:k)⁻¹))
  let f : Poly k := -c*«X» 2+C t*«X» 0
  let g : Poly k := «X» 1+C t*f
  let p : Poly k := «X» 0*«X» 1-c^2*(«X» 2)^2+C t*c*«X» 0*«X» 2
  have hs : tube α r (shift (pc r))=C t*g := by
    simp [tube,t,g,f,c,shift];ring
  have hl : tube α r (mild (pc r) t)=C t^2*f := by
    rw [mild,map_sub,hs]
    simp [tube,g];ring
  have hh : tube α r (strong (pc r) t)=C t^3*«X» 0 := by
    rw [strong,map_add,hl]
    simp [tube,f,c];ring
  have hp : tube α r (mixed (pc r) t)=C t^3*p := by
    simp only [mixed,map_sub,map_add,map_mul,hs]
    simp [tube,g,f,c,p]
    ring
  have hx (i:Fin 4) (hi:i≠0) : tube α r («X» i)=«X» i := by
    fin_cases i <;> simp_all [tube]
  have hw : wt B u = 3*pairs B u+3*high B u+2*odd B u+rest B u := by
    obtain ⟨ha,hb,hc⟩:=parts u B
    unfold wt
    omega
  change tube α r (adapted B (pc r) t u) = C t^wt B u * normal B t u
  simp only [adapted,map_mul,map_pow,hp,hh,hl,hs,
    hx 1 Dp,hx 2 Dp,hx 3 Dp]
  simp only [normal,hw,p,g,f,c,mul_pow,pow_add,pow_mul]
  ring

def signature (k:Type) [Field k] :
    MvPolynomial (Fin 4) k →+* MvPolynomial (Fin 4) k :=
  eval₂Hom C ![«X» 0*«X» 1^3*(1+«X» 2),«X» 0*«X» 1,2*«X» 0*«X» 1^2,«X» 3]

def sig (B:ℕ) (u:Index) := idx (main u) (load B u) (pairs B u) u.2.2
def scalar (k:Type) [Field k] (B:ℕ) (u:Index) := (-1:k)^odd B u*2^u.2.1

theorem normal_sign [CharP k 2130706433] (α:k) (B:ℕ) (u:Index) :
    signature k (MvPolynomial.map (Polynomial.evalRingHom α) (normal B (px-pc α) u)) =
      monomial (sig B u) 1 * (C (scalar k B u)*(1+«X» 2)^high B u) := by
  have h₂:(2:k)≠0 := by exact_mod_cast mt (CharP.cast_eq_zero_iff k 2130706433 2).mp Dp
  have hc:(C (2:k)⁻¹: MvPolynomial (Fin 4) k)*2=1 := by
    rw [show (2:MvPolynomial (Fin 4) k)=C (2:k) by rw [map_ofNat],←map_mul,inv_mul_cancel₀ h₂,map_one]
  have h₀: -C (2:k)⁻¹*(2*«X» 0*«X» 1^2: MvPolynomial (Fin 4) k)= -(«X» 0*«X» 1^2) := by
    linear_combination -«X» 0*«X» 1^2*hc
  have h₁: («X» 0*«X» 1^3*(1+«X» 2)*(«X» 0*«X» 1)-(C (2:k)⁻¹)^2*(2*«X» 0*«X» 1^2)^2 :
      MvPolynomial (Fin 4) k)=«X» 0^2*«X» 1^4*«X» 2 := by
    rw [←mul_pow,show C (2:k)⁻¹*(2*«X» 0*«X» 1^2:MvPolynomial (Fin 4) k)=«X» 0*«X» 1^2 by
      linear_combination «X» 0*«X» 1^2*hc]
    ring
  have hm:main u=2*pairs B u+high B u+odd B u+rest B u+speed B u+u.2.1 := by
    obtain ⟨_,_,_⟩:=parts u B
    unfold main
    omega
  have hn:load B u=4*pairs B u+3*high B u+2*odd B u+rest B u+speed B u+2*u.2.1 := by
    obtain ⟨_,_,_⟩:=parts u B
    unfold load
    omega
  simp only [normal,map_mul,map_sub,map_add,map_pow,map_neg,map_X,map_C,Polynomial.coe_evalRingHom,
    Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,sub_self,map_zero,zero_mul,add_zero]
  simp [signature,sig,←idx_mon,h₀,h₁,scalar]
  simp only [hm,hn,map_ofNat,mul_pow,pow_add,pow_mul]
  ring

end
section
variable {k:Type} [Field k] [CharP k 2130706433] {D B L:ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
set_option maxHeartbeats 1200000
set_option maxRecDepth 15000
private def mass (B:ℕ) (u:Index) := main u+load B u+pairs B u+u.2.2

private theorem sign_strict {a b:Col D B L}
    (hle:sig B b.val≤sig B a.val) (hm:mass B a.val≤mass B b.val) : b=a := by
  have h₀:=hle 0
  have h₁:=hle 1
  have h₂:=hle 2
  have h₃:=hle 3
  simp [sig,idx,Finsupp.single_apply] at h₀ h₁ h₂ h₃
  unfold mass at hm
  apply jet_injective D B L
  simp only [Prod.mk.injEq]
  omega

private theorem normal_independent (α:k) (f:Col D B L→k)
    (h:∑ e,C (f e)*MvPolynomial.map (Polynomial.evalRingHom α)
      (normal B (px-pc α) e.val)=0) (a:Col D B L) : f a=0 := by
  by_contra ha
  let I:=Finset.univ.filter (fun i:Col D B L => f i≠0)
  obtain ⟨i,hi,hr⟩:=Finset.exists_min_image I (fun i => mass B i.val)
    (show I.Nonempty from ⟨a,by simp [I,ha]⟩)
  have hz:=congrArg (signature k) h
  simp only [map_sum,map_mul,map_zero,normal_sign,show ∀ c:k,signature k (C c)=C c by
    intro c;simp [signature]] at hz
  have he:=congrArg (fun F:MvPolynomial (Fin 4) k => F.coeff (sig B i.val)) hz
  rw [coeff_sum,Finset.sum_eq_single i] at he
  · have h₂:(2:k)≠0 := by exact_mod_cast mt (CharP.cast_eq_zero_iff k 2130706433 2).mp Dp
    have hn:f i≠0:=(mem_filter.mp hi).2
    simp [coeff_C_mul,coeff_monomial_mul',←constantCoeff_eq,scalar,hn,h₂] at he
  · intro j _ hne
    by_cases hj:f j=0
    · simp [hj]
    have hn:¬sig B j.val≤sig B i.val :=
      fun q => hne (sign_strict q (hr j (by simp [I,hj])))
    simp [coeff_C_mul,coeff_monomial_mul',hn]
  · simp

theorem normal_dvd (α:k) (n:ℕ) (f:Col D B L→Polynomial k) :
    C (px-pc α)^n ∣ (∑ e,C (f e)*normal B (px-pc α) e.val) ↔
      ∀ e,(px-pc α)^n ∣ f e := by
  let t : Polynomial k := px-pc α
  have ht : t ≠ 0 := Polynomial.X_sub_C_ne_zero _
  have hc : (C t : Poly k) ≠ 0 := by simpa using ht
  constructor
  · induction n generalizing f with
    | zero => simp
    | succ n ih =>
      intro h
      rw [pow_succ'] at h
      have hz:(C t:Poly k) ∣ ∑ e,C (f e)*normal B t e.val := (dvd_mul_right ..).trans h
      have e:=map_dvd (MvPolynomial.map (Polynomial.evalRingHom α)) hz
      simp only [t,map_C,Polynomial.coe_evalRingHom,Polynomial.eval_sub,Polynomial.eval_X,
        Polynomial.eval_C,sub_self,map_zero,zero_dvd_iff,map_sum,map_mul] at e
      have hs (a:Col D B L) : t ∣ f a :=
        Polynomial.dvd_iff_isRoot.mpr (normal_independent α (fun b => (f b).eval α) e a)
      choose g hg using hs
      have he:(∑ a,C (f a)*normal B t a.val)=C t*∑ a,C (g a)*normal B t a.val := by
        simp only [hg,map_mul,mul_assoc,Finset.mul_sum]
      change C t * C t^n ∣ ∑ a,C (f a)*normal B t a.val at h
      rw [he] at h
      have h' := ih g ((mul_dvd_mul_iff_left hc).mp h)
      intro a
      rw [hg,pow_succ']
      exact mul_dvd_mul_left t (h' a)
  intro h
  exact Finset.dvd_sum fun a _ => dvd_mul_of_dvd_left (by simpa using map_dvd C (h a)) _

end
section
variable {k : Type} [Field k] [CharP k 2130706433] {D B L : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
set_option maxHeartbeats 1800000
private theorem cancel (t : Polynomial k) (ht : t ≠ 0) (n w : ℕ) (f : Polynomial k) :
    t^n ∣ t^w*f ↔ t^(n-w) ∣ f := by
  rcases le_total n w with h|h
  · rw [Nat.sub_eq_zero_of_le h,pow_zero,iff_true_intro (dvd_mul_of_dvd_left (pow_dvd_pow t h) f),
      iff_true_intro (one_dvd _)]
  conv_lhs => lhs; rw [← Nat.add_sub_of_le h,pow_add]
  exact mul_dvd_mul_iff_left (pow_ne_zero _ ht)

def draw (α r : k) (f : Col D B L → Polynomial k) :=
  ∑ e, C (f e) * adapted B (pc r) (px-pc α) e.val

theorem tube_draw (α r : k) (f : Col D B L → Polynomial k) (n : ℕ) :
    C (px-pc α)^n ∣ tube α r (draw α r f) ↔
    ∀ e, (px-pc α)^(n-wt B e.val) ∣ f e := by
  let t := px-pc α
  have he : tube α r (draw α r f) =
      ∑ e, C (t^wt B e.val * f e) * normal B t e.val := by
    rw [draw,map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [map_mul,tube_atom,show tube α r (C (f e))=C (f e) by simp [tube],map_mul,map_pow]
    dsimp [t]
    ring
  rw [he,normal_dvd α]
  exact forall_congr' fun e => cancel _ (Polynomial.X_sub_C_ne_zero _) _ _ _

end
end
section
set_option backward.isDefEq.respectTransparency false
open MvPolynomial Finset
open scoped Classical
variable {k : Type} [Field k] [CharP k 2130706433] {D B L : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
set_option maxHeartbeats 1800000
private def rep (D B L : ℕ) (r t : Polynomial k) :
    (Col D B L → Polynomial k) →ₗ[Polynomial k] Poly k :=
  Fintype.linearCombination (Polynomial k) (fun e => adapted B r t e.val)

private theorem rep_draw (α r : k) (f : Col D B L → Polynomial k) :
    rep D B L (pc r) (px-pc α) f = draw α r f := by
  simp only [rep,Fintype.linearCombination_apply,draw,smul_eq_C_mul]

private theorem rep_pack (f : Col D B L → Polynomial k) : rep D B L 0 0 f = pack f := by
  simp only [rep,Fintype.linearCombination_apply,pack,smul_eq_C_mul,mon,adapted_init,
    map_zero,sub_zero]

private theorem rep_inj (D B L : ℕ) (α r : k) :
    Function.Injective (rep D B L (pc r) (px-pc α)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f h
  rw [rep_draw] at h
  funext e
  by_contra he
  let n := (f e).natDegree + 1 + wt B e.val
  have hn := (tube_draw α r f n).mp (by rw [h,map_zero]; exact dvd_zero _) e
  have hd := Polynomial.natDegree_le_of_dvd hn he
  rw [Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one] at hd
  unfold n at hd
  omega

private theorem init_inj (k : Type) [Field k] [CharP k 2130706433] (D B L : ℕ) :
    Function.Injective (rep D B L (0 : Polynomial k) 0) := by
  let m : Col D B L → Fin 4 →₀ ℕ := fun e =>
    idx e.val.1.1 e.val.1.2 e.val.2.1 e.val.2.2
  have hi : Function.Injective m := by
    rintro ⟨⟨⟨i,j⟩,a,b⟩,hu⟩ ⟨⟨⟨i',j'⟩,a',b'⟩,hv⟩ h
    simp only [m] at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := idx_eq h
    rfl
  intro f g h
  rw [rep_pack,rep_pack] at h
  simp only [pack,mon,idx_mon] at h
  funext e
  exact (idx_coeff m hi f e).symm.trans
    ((congrArg (fun p : Poly k => p.coeff (m e)) h).trans (idx_coeff m hi g e))

private theorem move {R U V : Type} [CommRing R] [AddCommGroup U] [AddCommGroup V]
    [Module R U] [Module R V] {A B : U →ₗ[R] V}
    (ha : Function.Injective A) (hb : Function.Injective B)
    (he : LinearMap.range A = LinearMap.range B) :
    ∃ T : U ≃ₗ[R] U, ∀ f, B (T f) = A f := by
  refine ⟨((LinearEquiv.ofInjective A ha).trans (LinearEquiv.ofEq _ _ he)).trans
    (LinearEquiv.ofInjective B hb).symm,fun f => ?_⟩
  simp only [LinearEquiv.trans_apply,LinearEquiv.ofInjective_symm_apply,
    LinearEquiv.coe_ofEq_apply,LinearEquiv.ofInjective_apply]

/-- A polynomial change of columns records contact order in the row weights. -/
theorem change (D B L : ℕ) (α r : k) :
    ∃ T : ((Col D B L → Polynomial k) ≃ₗ[Polynomial k] (Col D B L → Polynomial k)),
    ∀ f n, C (px-pc α)^n ∣ tube α r (pack f) ↔
      ∀ e, (px-pc α)^(n-wt B e.val) ∣ T f e := by
  have he : LinearMap.range (rep D B L (0:Polynomial k) 0) =
      LinearMap.range (rep D B L (pc r) (px-pc α)) := by
    simp only [rep,Fintype.range_linearCombination]
    exact (space_eq D B L (pc r) (px-pc α)).symm
  obtain ⟨T,hT⟩ := move (init_inj k D B L) (rep_inj D B L α r) he
  refine ⟨T,fun f n => ?_⟩
  rw [← rep_pack,← hT,rep_draw,tube_draw]

end
section
open MvPolynomial Finset
open scoped Classical
variable {k : Type} [Field k] [CharP k 2130706433] {D B L : ℕ}
open Module
variable {κ : Type}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
set_option maxHeartbeats 1000000
theorem sections (I : Finset κ) (site value : κ → k) (hs : Set.InjOn site ↑I)
    (D B L N n R : ℕ) (q : κ → ℕ) (hq : ∀ i∈I, q i ≤ n)
    (hr : N*D + I.card*n ≤ R) :
    ∃ U : Submodule k (Col D B L → Polynomial k), Module.Finite k U ∧
      (∀ f, f ∈ U ↔ (∀ e, (f e).natDegree + N*(e.val.1.1+e.val.1.2+e.val.2.1) ≤ R) ∧
        ∀ i∈I, C (px-pc (site i))^(q i) ∣ tube (site i) (value i) (pack f)) ∧
      finrank k U + N * (∑ e:Col D B L,(e.val.1.1 + e.val.1.2 + e.val.2.1)) +
      (∑ i∈I, ∑ e:Col D B L,(q i - wt B e.val)) = Fintype.card (Col D B L) * (R+1) := by
  choose T hT using fun i : κ => change D B L (site i) (value i)
  obtain ⟨U,hfin,hmem,hcard⟩ := dim_crt I site hs
    (fun e : Col D B L => N*(e.val.1.1+e.val.1.2+e.val.2.1))
    (fun i e => q i - wt B e.val) T n R
    (fun i hi e => le_trans (Nat.sub_le _ _) (hq i hi))
    (fun e => le_trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left N (mem_box.mp e.property).1) _) hr)
  refine ⟨U,hfin,?_,?_⟩
  · intro f
    simp only [hmem,hT]
  · simpa only [Finset.mul_sum] using hcard

end
end Aster71.Plane.Jet
end
noncomputable section
namespace Aster71.Plane.Jet.Sieve
open MvPolynomial Finset
open scoped Classical
variable {k ι κ:Type} [Field k] [CharP k 2130706433] {G:Poly k} {d e β N:ℕ}
variable {g:ι→Polynomial k} {S:ι→k} {Γ:Finset ι}
  {I:Finset κ} {site value:κ→k}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
set_option maxHeartbeats 1300000
set_option maxRecDepth 14000
private theorem stop_tube (hp:Prime G) (hw:degreeOf 2 G=1) (hb:limited d e β G) (x r:k) :
    ¬C (px-pc x)^(d+e+1) ∣ tube x r G := by
  let t:=px-pc x
  let f:=fun u:Col d e β => G.coeff (key u)
  have hf:pack f=G := unpack_eq G hb
  obtain ⟨T,hT⟩:=change d e β x r
  have hu (u:Col d e β) : wt e u.val≤d+e := by
    obtain ⟨ha,hi,_⟩:=mem_box.mp u.property
    simp only [wt,rise]
    omega
  intro h
  rw [←hf] at h
  have he (u:Col d e β) : t ∣ T f u :=
    dvd_trans (show t∣t^(d+e+1-wt e u.val) from dvd_pow_self _ (by have := hu u;omega))
      ((hT f _).mp h u)
  choose W hW using he
  have ht:T f=t • W := funext hW
  have hh:f=t • T.symm W := by rw [←map_smul,←ht,T.symm_apply_apply]
  have hv:(C t:Poly k) ∣ G := by
    rw [←hf,hh,pack_smul]
    exact dvd_mul_right ..
  have hc:Prime (C t:Poly k) := (prime_C_iff _).mpr (Polynomial.prime_X_sub_C x)
  have hd:G∣C t := by
    obtain ⟨P,hP⟩:=hv
    have hit:=(hp.irreducible.isUnit_or_isUnit hP).resolve_left hc.not_unit
    rw [hP]
    exact (mul_dvd_mul_left (C t) (show P∣1 from hit.dvd)).trans (by rw [mul_one])
  obtain ⟨Q,hQ⟩:=hd
  have hq:Q≠0:=fun h => hc.ne_zero (by rw [hQ,h,mul_zero])
  have hr:degreeOf 2 (C t:Poly k)=0 := by simp
  rw [hQ,degreeOf_mul_eq hp.ne_zero hq,hw] at hr
  omega

private theorem max_dvd {P Q:Poly k} (n:ℕ) (h:¬P^(n+1)∣Q) :
    ∃ j:ℕ,j≤n ∧ P^j∣Q ∧ ¬P^(j+1)∣Q := by
  induction n with
  | zero => exact ⟨0,le_rfl,by simp,h⟩
  | succ n ih =>
    by_cases he:P^(n+1)∣Q
    · exact ⟨_,le_rfl,he,h⟩
    obtain ⟨j,hj,hu,hv⟩:=ih he
    exact ⟨j,hj.trans (Nat.le_succ n),hu,hv⟩

theorem data_of_prime (hp:Prime G) (hw:degreeOf 2 G=1)
    (hd:weightedTotalDegree total G=d) (he:weightedTotalDegree heat G=e) (hs:degreeOf 3 G=β)
    (hi:Set.InjOn site ↑I) (hl:∀ z∈Γ,(g z).natDegree≤N) (hz:∀ z∈Γ,see g S G z=0) :
    ∃ μ:κ→ℕ, Data Γ g S I site value G d e β N μ ∧ ∀ i,μ i≤d+e := by
  have hb:= (size_iff G d e β).mpr ⟨hd.le,he.le,hs.le⟩
  choose μ hμ using fun i => max_dvd _ (stop_tube hp hw hb (site i) (value i))
  exact ⟨μ,⟨hp.ne_zero,hd,he,hs,fun i _ => (hμ i).2.1,fun i _ => (hμ i).2.2,hi,hl,hz⟩,
    fun i => (hμ i).1⟩

end Aster71.Plane.Jet.Sieve
end
set_option maxHeartbeats 1500000
set_option maxRecDepth 17000
noncomputable section
namespace Aster71.Plane.Jet
open MvPolynomial Finset Sieve Cubic.Grid.Arc
open scoped Classical
variable {k:Type} [Field k] {P Q F G:Poly k} {D B L d b l:ℕ}
local notation "pc" => Polynomial.C
theorem Low.sub (hp:Low P D B L) (hq:Low Q D B L) : Low (P-Q) D B L := by
  rw [sub_eq_add_neg]
  exact hp.add hq.neg

theorem Low.time (hp:Low P D B L) : Low (dx P) D B L := by
  intro u hu
  apply hp
  by_contra hn
  apply mem_support_iff.mp hu
  rw [coeff_dx,notMem_support_iff.mp hn,map_zero]

private theorem Low.piece (i:Fin 4) {u:Fin 4→₀ℕ}
    (h:u∈(pderiv i P).support) : u+Finsupp.single i 1∈P.support := by
  by_contra hn
  apply mem_support_iff.mp h
  simp [coeff_pderiv,notMem_support_iff.mp hn]

theorem Low.vertical (hp:Low P D B L) : Low (pderiv 1 P) (D-1) (B-1) L := by
  intro u hu
  have h:=hp _ (Low.piece 1 hu)
  simp [Finsupp.single_apply] at h
  omega

theorem Low.along (hp:Low P D B L) : Low (drift P) D (B+1) L := by
  apply Low.add (hp.time.more le_rfl (Nat.le_succ B) le_rfl)
  intro u hu
  obtain ⟨i,hi,j,hj,rfl⟩:=Finset.mem_add.mp (support_mul _ _ hu)
  rw [support_X,mem_singleton] at hi
  subst i
  have h:=hp _ (Low.piece 0 hj)
  simp [Finsupp.single_apply] at h ⊢
  omega

theorem Low.equal (hp:Low P D B L) (y w:Polynomial k) (s t:k) :
    eval ![y,y.derivative,w,pc t] P=track y s t P := by
  conv_lhs => rhs;rw [P.as_sum]
  conv_rhs => rhs;rw [P.as_sum]
  rw [map_sum,map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [baseTerm_eq,(hp i hi).2.2.1,pow_zero,mul_one]
  simp [baseTerm,track]

def speedPart (P Q:Poly k) := Q*pderiv 1 P-P*pderiv 1 Q
def timePart (P Q:Poly k) := Q*drift P-P*drift Q
def motion (P Q:Poly k) := timePart P Q+speedPart P Q*«X» 2

theorem time_low (hp:Low P D B L) (hq:Low Q D B L) :
    Low (timePart P Q) (D+D) (B+(B+1)) (L+L) :=
  (hq.mul hp.along).sub (hp.mul hq.along)

theorem speed_low (hp:Low P D B L) (hq:Low Q D B L) :
    Low (speedPart P Q) (D+(D-1)) (B+(B-1)) (L+L) :=
  (hq.mul hp.vertical).sub (hp.mul hq.vertical)

theorem Low.deriv (hp:Low P D B L) : pderiv 2 P=0 := by
  apply MvPolynomial.ext
  intro u
  by_contra h
  have hne:(pderiv 2 P).coeff u≠0 := by simpa using h
  have hu:=hp _ (Low.piece 2 (mem_support_iff.mpr hne))
  simp [Finsupp.single_apply] at hu

theorem motion_at {y:Polynomial k} {s t:k} (hp:Low P D B L) (hq:Low Q D B L)
    (hF:F=P+Q*«X» 2) (h:track y s t F=0) :
    eval ![y,y.derivative,y.derivative.derivative,pc t] (motion P Q)=0 := by
  have hx:track y s t («X» 2)=pc s := by simp [track]
  rw [hF,map_add,map_mul,hx] at h
  have hh:=congrArg Polynomial.derivative h
  simp only [map_zero,Polynomial.derivative_mul,Polynomial.derivative_C,
    mul_zero,add_zero,Polynomial.derivative_add] at hh
  rw [motion,map_add,map_mul,eval_X,Matrix.cons_val_two,
    (time_low hp hq).equal _ _ s,(speed_low hp hq).equal _ _ s]
  change track y s t (timePart P Q)+track y s t (speedPart P Q)*y.derivative.derivative=0
  have hv : track y s t («X» 1)=y.derivative := by simp [track]
  simp only [timePart,speedPart,drift,map_sub,map_mul,map_add,hv]
  rw [chain,chain] at hh
  linear_combination (track y s t Q)*hh -
    (track y s t (dx Q)+y.derivative*track y s t (pderiv 0 Q)+
      y.derivative.derivative*track y s t (pderiv 1 Q))*h

theorem motion_live {y:Polynomial k} {s t:k} (hp:Low P D B L) (hq:Low Q D B L)
    (hF:F=P+Q*«X» 2) (h:track y s t F=0)
    (hq':track y s t Q ≠ 0) (hv:track y s t (pderiv 1 F)≠0) :
    eval ![y,y.derivative,y.derivative.derivative,pc t] (pderiv 2 (motion P Q))≠0 := by
  rw [motion,map_add,pderiv_mul,(time_low hp hq).deriv,
    (speed_low hp hq).deriv,zero_mul,zero_add,zero_add,pderiv_X_self,mul_one,
    (speed_low hp hq).equal _ _ s]
  suffices track y s t (speedPart P Q)=track y s t Q*track y s t (pderiv 1 F) by
    rw [this]
    exact mul_ne_zero hq' hv
  rw [hF,map_add,map_mul] at h
  rw [speedPart,hF,map_add,pderiv_mul,pderiv_X_of_ne (by decide: (2:Fin 4)≠1)]
  simp only [map_sub,map_mul,map_add,map_zero,mul_zero,add_zero]
  linear_combination -(track y s t (pderiv 1 Q))*h

end Aster71.Plane.Jet
end
