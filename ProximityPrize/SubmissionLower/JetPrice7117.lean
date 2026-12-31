import ProximityPrize.SubmissionLower.SexticPage
import ProximityPrize.SubmissionLower.QuinticSupply
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
set_option synthInstance.maxHeartbeats 240000
set_option Elab.async false
open Module
open scoped Classical
namespace JetVolume7111
variable {K L V : Type*} [Field K] [IsAlgClosed K] [Field L] [Algebra K L]
  [AddCommGroup V] [Module K V] [Module.Finite K V]
  {ι : Type*} [Fintype ι] [Nonempty ι]

omit [Nonempty ι] in
private theorem prod_specialize (φ : ι → V →ₗ[K] L) (x : L) (hx : x ≠ 0) :
    ∃ p : L →ₗ[K] K, p x ≠ 0 ∧ ∀ v, p (∏ i, φ i v) = ∏ i, p (φ i v) := by
  let b := Module.finBasis K V
  let s := insert x (insert x⁻¹ (Set.range (fun ij : ι × Fin (finrank K V) => φ ij.1 (b ij.2))))
  have hs : s.Finite := ((Set.finite_range _).insert _).insert _
  let A := Algebra.adjoin K s
  let : Algebra.FiniteType K A := Algebra.FiniteType.adjoin_of_finite hs
  obtain ⟨I,hI⟩ := Ideal.exists_maximal A
  let : I.IsMaximal := hI
  let : Field (A ⧸ I) := Ideal.Quotient.field I
  let : Module.Finite K (A ⧸ I) := finite_of_finite_type_of_isJacobsonRing K (A ⧸ I)
  let ψ : A →ₐ[K] K := (IsAlgClosed.lift : (A ⧸ I) →ₐ[K] K).comp (Ideal.Quotient.mkₐ K I)
  obtain ⟨p,hp⟩ := LinearMap.exists_extend (p:=A.toSubmodule) ψ.toLinearMap
  have eq (a : A) : p (a : L) = ψ a := DFunLike.congr_fun hp a
  refine ⟨p,?_,?_⟩
  · let a : A := ⟨x,Algebra.subset_adjoin (Set.mem_insert _ _)⟩
    let c : A := ⟨x⁻¹,Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩
    have hac : a*c = 1 := Subtype.ext (mul_inv_cancel₀ hx)
    change p (a : L) ≠ 0
    rw [eq]
    intro hz
    have bad := congrArg ψ hac
    simp [map_mul,hz] at bad
  · intro v
    have inside (i : ι) : φ i v ∈ A := by
      rw [← b.sum_repr v, map_sum]
      refine A.toSubmodule.sum_mem fun j _ => ?_
      rw [map_smul]
      exact A.toSubmodule.smul_mem _ (Algebra.subset_adjoin
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨(i,j),rfl⟩)))
    let a : ι → A := fun i => ⟨φ i v,inside i⟩
    change p (∏ i, A.val (a i)) = ∏ i, p (A.val (a i))
    rw [← map_prod]
    change p ((∏ i, a i : A) : L) = ∏ i, p (a i : L)
    simp only [eq, map_prod]

universe u
private theorem prod_rank_aux (n : ℕ) :
    ∀ (U : Type u) [AddCommGroup U] [Module K U] [Module.Finite K U]
      (φ : ι → U →ₗ[K] L), (∀ i, Function.Injective (φ i)) →
      ∀ (W : Submodule K L) [Module.Finite K W], finrank K W = n →
      (∀ v, ∏ i, φ i v ∈ W) → finrank K U ≤ finrank K W := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U _ _ _ φ hφ W _ hn hW
    rcases subsingleton_or_nontrivial U with hu|hu
    · exact (Module.finrank_eq_zero_of_subsingleton K U).trans_le (Nat.zero_le _)
    obtain ⟨v,hv⟩ := exists_ne (0 : U)
    have hx : ∏ i, φ i v ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ he =>
      hv (hφ i (he.trans (map_zero (φ i)).symm))
    obtain ⟨p,hp,he⟩ := prod_specialize φ _ hx
    let T := W ⊓ LinearMap.ker p
    have ht : T < W := lt_of_le_not_ge inf_le_left fun h => hp (h (hW v)).2
    have lt := Submodule.finrank_lt_finrank_of_lt ht
    let i : ι := Classical.arbitrary ι
    let f := p.comp (φ i)
    let g : ι → f.ker →ₗ[K] L := fun j => (φ j).comp f.ker.subtype
    have hi := ih (finrank K T) (lt.trans_eq hn) f.ker g
      (fun j => (hφ j).comp Subtype.val_injective) T rfl (by
        intro y
        refine ⟨hW y.val,LinearMap.mem_ker.mpr ?_⟩
        change p (∏ j, φ j y.val) = 0
        rw [he]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (show p (φ i y.val) = 0 from y.property))
    have hr := f.finrank_range_add_finrank_ker
    have ho := f.range.finrank_le
    rw [Module.finrank_self] at ho
    omega

theorem product_rank (φ : ι → V →ₗ[K] L) (hφ : ∀ i, Function.Injective (φ i))
    (W : Submodule K L) [Module.Finite K W] (hW : ∀ v, ∏ i, φ i v ∈ W) :
    finrank K V ≤ finrank K W :=
  prod_rank_aux _ V φ hφ W rfl hW

end JetVolume7111

set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
namespace Iris71.Geo.Radial
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
set_option synthInstance.maxHeartbeats 240000

namespace Gen

def window (Δ : Finset K) (Z₅ : K → Fin 5 → Ω) (m : ℕ) (r : Fin 3 → ℕ) :
    Submodule Ω V₃ where
  carrier := {f | (∀ i, degreeOf i f ≤ r i) ∧ ∀ z ∈ Δ, f ∈ thick (basePoint (Z₅ z)) m}
  zero_mem' := ⟨fun _ => by simp, fun _ _ => Ideal.zero_mem _⟩
  add_mem' := fun hf hg => ⟨fun i => (degreeOf_add_le ..).trans (max_le (hf.1 i) (hg.1 i)),
    fun z hz => Ideal.add_mem _ (hf.2 z hz) (hg.2 z hz)⟩
  smul_mem' := by
    intro a f hf
    constructor
    · intro i
      apply degreeOf_le_iff.mpr
      intro x hx
      exact degreeOf_le_iff.mp (hf.1 i) _ (MvPolynomial.support_smul hx)
    intro z hz
    rw [smul_eq_C_mul]
    exact Ideal.mul_mem_left _ _ (hf.2 z hz)

variable {Δ : Finset K} {Z₅ : K → Fin 5 → Ω} {Y₂ : K → Fin 2 → Ω}
variable {p m : ℕ} {r : Fin 3 → ℕ} {μ u s : ℚ}

instance : Module.Finite Ω (window Δ Z₅ m r) := by
  have h : window Δ Z₅ m r ≤ restrictDegree (Fin 3) Ω (univ.sup r) := by
    intro f hf
    rw [mem_restrictDegree]
    exact fun e he i => (degreeOf_le_iff.mp (hf.1 i) _ he).trans (le_sup (mem_univ i))
  exact Submodule.finiteDimensional_of_le h

theorem window_le (ha : r 1 < p) (he : ∀ z ∈ Δ, Z₅ z 4 = Z₅ z 3^p)
    (hy : ∀ z ∈ Δ, Y₂ z = ![Z₅ z 3,Z₅ z 0])
    (hi : Set.InjOn Y₂ (Δ:Set K)) (hc : PointPrice Y₂ Δ μ) (hm : 0 ≤ μ) (hp : 0 < m)
    (hu : 0 ≤ u) (hl : u < 1) (hs : μ*((1-s^2)*r 0) ≤ u*m)
    (hcut : JetVolume7111.Enhanced (r 0) ↑(r 1+p*r 2) m s (cost u) Δ.card u) :
    (finrank Ω (window Δ Z₅ m r):ℚ) ≤ ticket (r 0) (r 1+p*r 2) s := by
  let W := window Δ Z₅ m r
  let T := (collapse p).toLinearMap.comp W.subtype
  have hT : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    intro x hx
    apply Subtype.ext
    exact by_contra fun hn => (collapse_bounds hn ((x.property.1 1).trans_lt ha)).1 hx
  rw [← LinearMap.finrank_range_of_inj hT]
  apply ticket_bound (d:=r 0) (e:=r 1+p*r 2) hi hc hm hp hu hl hs hcut
  · rintro _ ⟨f,rfl⟩
    change degreeOf 0 (collapse p f.val) ≤ _ ∧ degreeOf 1 (collapse p f.val) ≤ _
    by_cases hf : f.val = 0
    · simp [hf]
    obtain ⟨_,h₁,h₂⟩ := collapse_bounds hf ((f.property.1 1).trans_lt ha)
    exact ⟨h₁.trans (Nat.add_le_add (f.property.1 1) (Nat.mul_le_mul_left _ (f.property.1 2))),
      h₂.trans (f.property.1 0)⟩
  rintro _ ⟨f,rfl⟩ z hz
  rw [hy z hz]
  exact collapse_order (he z hz) (f.property.2 z hz)

variable {F D N J : R} {G : Root F}

theorem sweep_rank (law : Law F J N D G) (V : Submodule Ω (Root F))
    [Module.Finite Ω V] (c : ℕ)
    (hv : ∀ x ∈ V, ∃ f ∈ window Δ Z₅ m r, unitMap (Fin 3) Ω f = sweep (plane F) x c) :
    finrank Ω V ≤ finrank Ω (window Δ Z₅ m r) := by
  letI : Fact (Irreducible (plane F)) := ⟨law.irred⟩
  let L := AlgebraicClosure Scalar
  let χ : Scalar →ₐ[Ω] L := IsScalarTower.toAlgHom Ω Scalar L
  obtain ⟨τ,_,_,hn⟩ := normOf_factor law.irred.ne_zero χ
  letI : Nonempty (Fin (plane F).natDegree) := ⟨⟨0, by
    rw [plane_degree law.free]
    exact law.balance.positive⟩⟩
  let b := χ (plane F).leadingCoeff ^ c
  have hb : b ≠ 0 := pow_ne_zero _ ((map_ne_zero_iff _ χ.injective).mpr
    (Polynomial.leadingCoeff_ne_zero.mpr law.irred.ne_zero))
  let g := b⁻¹ • (χ.comp (unitMap (Fin 3) Ω)).toLinearMap
  let φ := fun i => (τ i).toLinearMap.comp V.subtype
  have hφ : ∀ i, Function.Injective (φ i) := fun i => (τ i).injective.comp Subtype.val_injective
  apply le_trans _ (Submodule.finrank_map_le g (window Δ Z₅ m r))
  apply JetVolume7111.product_rank φ hφ
  intro x
  obtain ⟨f,hf,he⟩ := hv x x.property
  refine ⟨f,hf,?_⟩
  change b⁻¹ * χ (unitMap (Fin 3) Ω f) = ∏ i, τ i x.val
  rw [he,sweep,map_mul,map_pow,hn,inv_mul_cancel_left₀ hb]

end Gen

namespace Gen
variable {F D N J Q : R} {G : Root F}
variable {Δ : Finset K} {Z₅ : K → Fin 5 → Ω} {Y₂ : K → Fin 2 → Ω}
variable {d w A B i j k n m c τ p : ℕ} {μ u s : ℚ}
variable [Fact (Irreducible (plane F))]

def profile (F : R) (G : Root F) : R →ₗ[Ω] Polynomial (Root F) where
  toFun f := Polynomial.taylor G (vertical F f)
  map_add' := by intros;rw [map_add,map_add]
  map_smul' := by
    intro a f
    rw [smul_eq_C_mul,map_mul,vertical_free _ (degreeOf_C ..)]
    change Polynomial.taylor G (Polynomial.C (AdjoinRoot.mk (plane F) (plane (algebraMap Ω R a))) * _) = a • _
    rw [plane.commutes]
    change Polynomial.taylor G (Polynomial.C (algebraMap Ω (Root F) a) * _) = _
    rw [Polynomial.C_mul',map_smul,algebraMap_smul]

def flag (F : R) (G : Root F) (S : System) (j : ℕ) : Submodule Ω S :=
  (⨅ i ∈ range j, LinearMap.ker
    (((Polynomial.lcoeff (Root F) i).restrictScalars Ω).comp ((profile F G).comp S.subtype)))

theorem flag_iff {S : System} (x : S) :
    x ∈ flag F G S j ↔ (Polynomial.X - Polynomial.C G)^j ∣ vertical F (x:R) := by
  rw [Polynomial.X_sub_C_pow_dvd_iff,Polynomial.X_pow_dvd_iff]
  simp only [flag,Submodule.mem_iInf,mem_range,LinearMap.mem_ker]
  rfl

theorem profile_coeff {P : Polynomial (Root F)}
    (he : vertical F Q = (Polynomial.X - Polynomial.C G)^j * P) :
    (profile F G Q).coeff j = P.eval G := by
  change (Polynomial.taylor G (vertical F Q)).coeff j = _
  rw [he,Polynomial.taylor_mul,Polynomial.taylor_pow,Polynomial.taylor_X_sub_C,
    show j = j+0 by omega]
  simpa only [Nat.add_zero,Polynomial.coeff_zero_eq_eval_zero,Polynomial.taylor_eval,zero_add] using
    Polynomial.coeff_X_pow_mul (Polynomial.taylor G P) j 0

def dims (x y a b d w A B k j : ℕ) :=
  let r := k-j-j
  widths x y a b (d-j+(x-1)*r) (w-2*j+(y-1)*r) (A+a*r) (B+b*r)

theorem sweep_mem (law : Law F J N D G) (hq : Dims Q d w A B) (hj : j ≤ k)
    (hd : k ≤ d) (hw : 2*k ≤ w) (hk : degreeOf 2 Q ≤ k)
    (hfact : (j.factorial : Ω) ≠ 0) (hc : c ≤ τ) (hm : c*i+c*j+τ*(m-1) < n)
    (hreg : ∀ z ∈ Δ, Regular F J D (Z₅ z))
    {v : R} (hon : ∀ z ∈ Δ, WOrd (jetWeights τ c c) (Z₅ z) (F^i*v) n)
    (he : vertical F v = vertical F Q)
    (hdiv : (Polynomial.X - Polynomial.C G)^j ∣ vertical F v) :
    ∃ f ∈ window Δ Z₅ m (dims (planeX F) (planeY F) (planeA F) (planeB F) d w A B k j),
      unitMap (Fin 3) Ω f = sweep (plane F)
        (residue F D ^ (k-j-j) * (profile F G v).coeff j)
        (w-2*j+(planeY F-1)*(k-j-j)) := by
  obtain ⟨P,hP⟩ := hdiv
  rw [profile_coeff hP]
  have hq' := he.symm.trans hP
  have hp : P.natDegree ≤ j+(k-j-j) := by
    have hu : (vertical F Q).natDegree ≤ k :=
      Polynomial.natDegree_map_le.trans ((unpack_degree 2 Q).trans hk)
    by_cases hz : P = 0
    · simp [hz]
    rw [hq',Polynomial.natDegree_mul (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero G)) hz,
      Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C] at hu
    omega
  have hr := law.balance.cap hq hq' (hj.trans hd) (by omega) hp
  have hb := sweep_bound law.irred.ne_zero (plane_degree law.free) law.balance.ordered (plane_cap law.free) hr
  obtain ⟨f,hf⟩ := hb.polynomial
  refine ⟨f,⟨hb.degree hf,?_⟩,hf⟩
  intro z hz
  have hle : degreeOf 2 v ≤ max j (degreeOf 2 v) := le_max_right _ _
  exact Order.thick (sweep_order law.irred.ne_zero (plane_cap law.free) hr
    (law.visit (hreg z hz) hle hP (le_max_left _ _) hfact
      ((hreg z hz).order law.prime.ne_zero hc (hon z hz) (by rwa [mul_add]) _) _)) hf
end Gen
namespace Sextic
open Gen
def slot (q : Tray) (i k j : ℕ) :=
  Gen.dims q.x q.y q.a q.b (q.depth i) (q.room i) (q.left i) (q.right i) k j

structure WideRow (q : Tray) (i τ t c n p M : ℕ) (μ : ℚ) where
  k : ℕ
  m : ℕ → ℕ
  u : ℕ → ℚ
  s : ℕ → ℚ
  hd : k ≤ q.depth i
  hw : 2*k ≤ q.room i
  hx : ∀ j ≤ k, (j.factorial : Ω) ≠ 0
  ht : ∀ j ≤ k, t*i+c*j+τ*(m j-1) < n
  ha : ∀ j ≤ k, slot q i k j 1 < p
  hm : ∀ j ≤ k, 0 < m j
  hu : ∀ j ≤ k, 0 ≤ u j
  hl : ∀ j ≤ k, u j < 1
  hs : ∀ j ≤ k, μ*((1-(s j)^2)*(slot q i k j 0)) ≤ u j*m j
  cut : ∀ j ≤ k, let r := slot q i k j;
    JetVolume7111.Enhanced (r 0) ↑(r 1+p*r 2) (m j) (s j) (cost (u j)) M (u j)

variable {F : R} {H : Flow.Raw} {G : Root F} [Fact (Irreducible (plane F))]
variable {L T den num : V₃} {d A B i τ t c n p M d₀ w₀ k : ℕ}
variable {μ : ℚ} {q : Tray} {U : System} {P : Ideal R}
variable {Δ : Finset K} {Z₅ : K → Fin 5 → Ω} {Y₂ : K → Fin 2 → Ω}

def WideRow.pay (r : WideRow q i τ t c n p M μ) :=
  ∑ j ∈ range (r.k+1), let v := slot q i r.k j; ticket (v 0) (v 1+p*v 2) (r.s j)

theorem wide_step (law : Law F (jetH H) (topH H) (botH H) G) (l : PlaneLaw P F d)
    (reg : ∀ z ∈ Δ, Regular F (jetH H) (botH H) (Z₅ z))
    (hc : c ≤ τ) (he : ∀ z ∈ Δ, Z₅ z 4 = Z₅ z 3^p)
    (hy : ∀ z ∈ Δ, Y₂ z = ![Z₅ z 3,Z₅ z 0]) (hi : Set.InjOn Y₂ (Δ:Set K))
    (hprice : PointPrice Y₂ Δ μ) (hμ : 0 ≤ μ)
    (hU : U ≤ bin (tray F A B d₀ w₀) 0 0)
    (hon : ∀ v ∈ U, ∀ z ∈ Δ, WOrd (jetWeights τ c c) (Z₅ z) v n)
    (r : WideRow (tray F A B d₀ w₀) i τ c c n p Δ.card μ) :
    (finrank Ω (successive U F i):ℚ) - finrank Ω (successive U F (i+1)) ≤
      strip (tray F A B d₀ w₀) i (r.k+1) + r.pay := by
  have hfin := Submodule.finiteDimensional_of_le (success_le l hU (i+1))
  refine step_bound law l hU i (r.k+1) r.pay ?_
  intro S inst hs Q hq hv
  have hd := fun v => (fringe_size (hq v)).1
  have hk := fun v => (fringe_size (hq v)).2
  let q := tray F A B d₀ w₀
  let fee := fun j => let v := slot q i r.k j; ticket (v 0) (v 1+p*v 2) (r.s j)
  have hstep (j : ℕ) (hj : j ≤ r.k) :
      (finrank Ω (Gen.flag F G S j):ℚ) ≤ finrank Ω (Gen.flag F G S (j+1)) + fee j := by
    let b := residue F (botH H)^(r.k-j-j)
    let φ : (Gen.flag F G S j) →ₗ[Ω] Root F := b •
      (((Polynomial.lcoeff (Root F) j).restrictScalars Ω).comp
        (((Gen.profile F G).comp S.subtype).comp (Gen.flag F G S j).subtype))
    have hφ : (finrank Ω (LinearMap.range φ):ℚ) ≤ fee j := by
      apply le_trans _ (window_le (r.ha j hj) he hy hi hprice hμ (r.hm j hj)
        (r.hu j hj) (r.hl j hj) (r.hs j hj) (r.cut j hj))
      rw [Nat.cast_le]
      refine sweep_rank law _ (q.room i-2*j+(planeY F-1)*(r.k-j-j)) ?_
      rintro _ ⟨v,rfl⟩
      exact sweep_mem law (hd v.val) hj r.hd r.hw (hk v.val) (r.hx j hj) hc
        (r.ht j hj) reg (hon _ (hs v.val.property)) (hv v.val) ((flag_iff _).mp v.property)
    have hker : (LinearMap.ker φ).map (Gen.flag F G S j).subtype ≤ Gen.flag F G S (j+1) := by
      rintro _ ⟨v,hv',rfl⟩
      simp only [Gen.flag,Submodule.mem_iInf,mem_range,LinearMap.mem_ker]
      intro u hu
      by_cases hu' : u = j
      · subst u
        have hbn : b ≠ 0 := pow_ne_zero _ law.bottom_ne
        exact (mul_eq_zero.mp (show b * (Gen.profile F G v.val.val).coeff j = 0 from hv')).resolve_left hbn
      have h := v.property
      simp only [Gen.flag,Submodule.mem_iInf,mem_range,LinearMap.mem_ker] at h
      exact h u (by omega)
    have hl := Submodule.finrank_mono hker
    rw [←(Submodule.equivMapOfInjective _ (Gen.flag F G S j).subtype_injective
      (LinearMap.ker φ)).finrank_eq] at hl
    rw [←LinearMap.finrank_range_add_finrank_ker (K:=Ω) (V:=↥(Gen.flag F G S j)) (V₂:=Root F) φ,Nat.cast_add,add_comm]
    exact add_le_add (Nat.cast_le.mpr hl) hφ
  have hzero : Gen.flag F G S 0 = ⊤ := by simp [Gen.flag]
  have hacc (n : ℕ) (hn : n ≤ r.k+1) :
      (finrank Ω S:ℚ) ≤ finrank Ω (Gen.flag F G S n) + ∑ j ∈ range n, fee j := by
    induction n with
    | zero => rw [hzero,finrank_top]; simp
    | succ n ih =>
      rw [sum_range_succ]
      linarith only [ih (by omega),hstep n (by omega)]
  have hlast : (Gen.flag F G S (r.k+1)).map S.subtype ≤ times F (successive U F (i+1)) := by
    rintro _ ⟨v,hv',rfl⟩
    have hv₀ : vertical F (v:R) = 0 := by
      by_contra hn
      have ht := Polynomial.natDegree_le_of_dvd ((flag_iff _).mp hv') hn
      rw [Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,hv] at ht
      have hu : (vertical F (Q v)).natDegree ≤ r.k :=
        Polynomial.natDegree_map_le.trans ((unpack_degree 2 _).trans (hk v))
      omega
    obtain ⟨a,ha⟩ := vertical_dvd law.prime law.free law.balance.positive hv₀
    exact ⟨a,success_step.mpr (by rw [←ha];exact hs v.property),ha.symm⟩
  have hl := Submodule.finrank_mono hlast
  rw [rank_times law.prime.ne_zero,←(Submodule.equivMapOfInjective S.subtype
    S.subtype_injective (Gen.flag F G S (r.k+1))).finrank_eq] at hl
  exact (hacc _ le_rfl).trans (add_le_add (Nat.cast_le.mpr hl) le_rfl)

end Sextic
namespace Sextic
structure WidePricing (q : Tray) (i τ t c cut p M R₀ : ℕ) (μ : ℚ) (B : ℕ → ℕ → ℚ) : Prop where
  nonneg : ∀ j ≤ limit q i, ∀ m < R₀, 0 ≤ B j m
  rows : ∀ n, start i τ t cut ≤ n → ∃ r : WideRow q i τ t c (n+1) p M μ,
    r.k = min (limit q i) ((n-start i τ t cut)/c) ∧ r.pay ≤ residual q i τ t c cut R₀ n B

variable {F : R} {H : Flow.Raw} {G : Root F} [Fact (Irreducible (plane F))]
variable {L T den num : V₃} {d A B i τ t c n p M d₀ w₀ k cut R₀ I₀ : ℕ}
variable {μ : ℚ} {q : Tray} {U : System} {P : Ideal R}
variable {Δ : Finset K} {Z₅ : K → Fin 5 → Ω} {Y₂ : K → Fin 2 → Ω}

theorem wide_level
    (law : Law F (jetH H) (topH H) (botH H) G) (l : PlaneLaw P F d)
    (reg : ∀ z ∈ Δ, Regular F (jetH H) (botH H) (Z₅ z))
    (hc₀ : 0 < c) (hc : c ≤ τ) (he : ∀ z ∈ Δ, Z₅ z 4 = Z₅ z 3^p)
    (hy : ∀ z ∈ Δ, Y₂ z = ![Z₅ z 3,Z₅ z 0]) (hi : Set.InjOn Y₂ (Δ:Set K))
    (hprice : PointPrice Y₂ Δ μ) (hμ : 0 ≤ μ)
    (hU : U ≤ bin (tray F A B d₀ w₀) 0 0)
    (hon : ∀ v ∈ U, ∀ z ∈ Δ, WOrd (jetWeights τ c c) (Z₅ z) v (n+1))
    (hend : bin (tray F A B d₀ w₀) I₀ 0 = ⊥)
    (b : ℕ → ℕ → ℕ → ℚ)
    (hpay : ∀ i < I₀, WidePricing (tray F A B d₀ w₀) i τ c c cut p Δ.card R₀ μ (b i)) :
    (finrank Ω U:ℚ) ≤ ∑ i ∈ range I₀, amount (tray F A B d₀ w₀) i τ c c cut R₀ n (b i) := by
  have hs := le_bot_iff.mp ((success_le l hU I₀).trans_eq hend)
  let rank := fun i => (finrank Ω (successive U F i):ℚ)
  have ht₀ : (finrank Ω U:ℚ) = ∑ i ∈ range I₀, (rank i - rank (i+1)) := by
    rw [sum_range_sub']
    unfold rank
    rw [success_zero,hs,finrank_bot,Nat.cast_zero,sub_zero]
  rw [ht₀]
  apply sum_le_sum
  intro i hi'
  have pr := hpay i (mem_range.mp hi')
  unfold amount
  by_cases h : n < start i τ c cut
  · refine (empty_step law l hU i).trans (le_add_of_le_of_nonneg (early h) ?_)
    exact sum_nonneg fun j hj =>
      course_nn (pr.nonneg j (Nat.le_of_lt_succ (mem_range.mp hj))) _ _ _
  obtain ⟨r,hk',hr⟩ := pr.rows n (le_of_not_gt h)
  refine (wide_step law l reg hc he hy hi hprice hμ hU hon r).trans (add_le_add ?_ hr)
  rw [hk']
  exact late hc₀ (le_of_not_gt h)


lemma wide_amount_sum {q : Tray} {i τ t c cut p M R₀ : ℕ} {μ : ℚ} {b : ℕ → ℕ → ℚ}
    (pr : WidePricing q i τ t c cut p M R₀ μ b) (H₀ : ℕ) :
    (∑ n ∈ range H₀, amount q i τ t c cut R₀ n b) ≤
      (start i τ t cut:ℚ) * strip q i 0 +
      c * (∑ j ∈ range (limit q 0), strip q i (j+1)) + τ * volume q i R₀ b := by
  have hlim : limit q i ≤ limit q 0 := by unfold limit Tray.depth Tray.room; omega
  unfold amount upfront residual volume
  rw [sum_add_distrib,sum_add_distrib]
  refine add_le_add (add_le_add (pulse_sum (strip_nn ..) ..) ?_) ?_
  · refine (course_sum (x:=fun j => strip q i (j+1)) (N:=limit q i)
      (fun _ _ => strip_nn ..) _ _ _).trans ?_
    exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (range_mono hlim) (fun _ _ _ => strip_nn ..)) (Nat.cast_nonneg _)
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun j hj =>
    course_sum (pr.nonneg j (Nat.le_of_lt_succ (mem_range.mp hj))) _ _ _


lemma wide_charges_sum {q : Tray} {τ t c cut p M I₀ R₀ : ℕ} {μ : ℚ} {b : ℕ → ℕ → ℕ → ℚ}
    (pr : ∀ i < I₀, WidePricing q i τ t c cut p M R₀ μ (b i)) (H₀ : ℕ) :
    (∑ n ∈ range H₀, ∑ i ∈ range I₀, amount q i τ t c cut R₀ n (b i)) ≤
      bill q τ t c cut I₀ R₀ b := by
  rw [sum_comm]
  refine (sum_le_sum (fun i hi => wide_amount_sum (pr i (mem_range.mp hi)) H₀)).trans ?_
  unfold bill start
  simp only [Nat.cast_add,Nat.cast_mul,add_mul,sum_add_distrib,mul_assoc,←mul_sum]
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) le_rfl
  · exact mul_le_mul_of_nonneg_left (weighted_tail ..) (Nat.cast_nonneg _)
  · exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (tail_sum ..) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  rw [sum_comm]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => tail_sum ..) (Nat.cast_nonneg _)

theorem wide_total {F : R} {H : Flow.Raw} {G : Root F} [Fact (Irreducible (plane F))]
    {d A B τ c p d₀ w₀ cut R₀ I₀ : ℕ} {μ : ℚ} {P : Ideal R}
    {Δ : Finset K} {Z₅ : K → Fin 5 → Ω} {Y₂ : K → Fin 2 → Ω}
    (law : Law F (jetH H) (topH H) (botH H) G) (l : PlaneLaw P F d) (graph : InGraph P F H)
    (reg : ∀ z ∈ Δ, Regular F (jetH H) (botH H) (Z₅ z))
    (hc₀ : 0 < c) (hc : c ≤ τ) (he : ∀ z ∈ Δ, Z₅ z 4 = Z₅ z 3^p)
    (hY : ∀ z ∈ Δ, Y₂ z = ![Z₅ z 3,Z₅ z 0]) (hi : Set.InjOn Y₂ (Δ:Set K))
    (hprice : PointPrice Y₂ Δ μ) (hμ : 0 ≤ μ)
    (U : ℕ → System) (hU : ∀ n, U n ≤ bin (tray F A B d₀ w₀) 0 0)
    (hon : ∀ n, ∀ v ∈ U n, ∀ z ∈ Δ, WOrd (jetWeights τ c c) (Z₅ z) v (n+1))
    (hend : bin (tray F A B d₀ w₀) I₀ 0 = ⊥)
    (b : ℕ → ℕ → ℕ → ℚ)
    (hpay : ∀ i < I₀, WidePricing (tray F A B d₀ w₀) i τ c c cut p Δ.card R₀ μ (b i)) (H₀ : ℕ) :
    (∑ n ∈ range H₀, (finrank Ω (U n):ℚ)) ≤ bill (tray F A B d₀ w₀) τ c c cut I₀ R₀ b := by

  refine le_trans (sum_le_sum ?_) (wide_charges_sum hpay H₀)
  intro n _
  exact wide_level law l reg hc₀ hc he hY hi hprice hμ (hU n) (hon n) hend b hpay

variable {i j k τ t c cut p M m n R₀ d e : ℕ} {μ : ℚ} {q : Tray}

structure WideTable (q : Tray) (i τ c cut p M R₀ : ℕ) (μ : ℚ) (b : ℕ → ℕ → ℚ) : Prop where
  nonneg : ∀ j ≤ limit q i, ∀ m < R₀, 0 ≤ b j m
  price : ∀ j k m : ℕ, j ≤ k → k ≤ limit q i → c*(k-j) < τ*(m+1) →
    let r := slot q i k j
    r 1 < p ∧ PriceAt μ (r 0) (r 1+p*r 2) (cut+m+1) M (if m < R₀ then b j m else 0)

theorem WideTable.pricing {b : ℕ → ℕ → ℚ} (tab : WideTable q i τ c cut p7000 M R₀ μ b)
    (hc : 0 < c) (hu : 0 < τ) (hw : q.capW < p7000) (t : ℕ) :
    WidePricing q i τ t c cut p7000 M R₀ μ b := by
  refine ⟨tab.nonneg,?_⟩
  intro n hn
  let k := min (limit q i) ((n-start i τ t cut)/c)
  let m := fun j => (n-(start i τ t cut+c*j))/τ
  have hk : k ≤ limit q i := min_le_left _ _
  have hh (j : ℕ) (hj : j ≤ k) := pricing_time (q:=q) hc hu hn hj
  have hp (j : ℕ) (hj : j ≤ k) := tab.price j k (m j) hj hk (hh j hj).2.2.1
  have hprice (j : ℕ) (hj : j ≤ k) := (hp j hj).2
  unfold PriceAt at hprice
  choose! u s hs using hprice
  have hkd : k ≤ q.depth i := hk.trans (min_le_left _ _)
  have hkw : 2*k ≤ q.room i := by unfold limit at hk;omega
  let row : WideRow q i τ t c (n+1) p7000 M μ :=
    ⟨k,fun j => cut+m j+1,u,s,hkd,hkw,fun j hj => factorial_ne
      (by unfold Tray.room at hkw;omega),fun j hj => (hh j hj).2.2.2,
      fun j hj => (hp j hj).1,fun _ _ => Nat.succ_pos _,fun j hj => (hs j hj).1,
      fun j hj => (hs j hj).2.1,fun j hj => (hs j hj).2.2.1,fun j hj => (hs j hj).2.2.2.1⟩
  refine ⟨row,rfl,?_⟩
  unfold WideRow.pay residual
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hk))
    (fun j hj _ => course_nn (tab.nonneg j (Nat.le_of_lt_succ (mem_range.mp hj))) _ _ _))
  apply sum_le_sum
  intro j hj
  have hj' : j ≤ k := Nat.le_of_lt_succ (mem_range.mp hj)
  refine (hs j hj').2.2.2.2.trans ?_
  have hn' := tab.nonneg j (hj'.trans hk)
  split
  next h => exact course_le hn' h (hh j hj').1 (hh j hj').2.1
  exact course_nn hn' _ _ _

end Sextic
namespace Sextic
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {P : Ideal R} {F : R} {H : Raw} {g : Decoders} {s : K} {Γ : Finset K}
variable {d A B τ t c d₀ w₀ cut R₀ I₀ M : ℕ} {μ : ℚ}


theorem wide_bad {t : Finset K} {G : Root F} (price : PointPrice (pair g s) t μ)
    (hμ : 0 ≤ μ) (hr : μ*150 ≤ 1/10)
    (hs : Γ ⊆ t) (q : PlaneLaw P F d) (p : InGraph P F H)
    (l : Law F (jetH H) (topH H) (botH H) G) (light : TwoLight P)
    (on₀ : On g s P Γ) (nz : ∀ z ∈ Γ, ¬Regular F (jetH H) (botH H) (point g s z))
    (hx : planeX F ≤ 25) (hy : planeY F = 1)
    (ha : 0 < planeA F) (ha' : planeA F ≤ 11000) (hb : 0 < planeB F) :
    (Γ.card:ℚ) ≤ 10000*p7000*planeB F := by
  obtain ⟨f,hf,he,hd,hz⟩ := exception_bound q p light l
    (by rw [hy];unfold p7000;omega)
  rw [badHeight,hy] at he
  simp only [mul_one] at he
  have hd' : degreeOf 1 f ≤ 150 := hd.trans (by unfold badDegree;rw [hy];omega)
  have hc := repeat_bound (d:=150) (m:=1) (e:=6*(planeA F+p7000*planeB F))
    (u:=1/10) (pair_injective g s).injOn (restrict_price price hs) hμ (by decide) (by norm_num)
    (by simpa using hr) hf he hd'
    (fun z he => hz _ (seeds_eq g s z) (on₀ z he F q.mem) (on₀ z he (jetH H) p.graph.law) (nz z he))
  have hu : cost (1/10) ≤ 10 := by norm_num [cost]
  have hk := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu (show (0:ℚ) ≤ 150 by norm_num))
    (show (0:ℚ) ≤ 6*((planeA F:ℚ)+p7000*planeB F) by positivity)
  have ha₁ : (planeA F:ℚ) ≤ 11000 := by exact_mod_cast ha'
  have hb₁ : 1 ≤ (planeB F:ℚ) := by exact_mod_cast hb
  push_cast at hc
  norm_num [p7000] at hk hc ⊢
  linarith only [hk,hc,ha₁,hb₁]

theorem wide_bound (l : PlaneLaw P F d) (graph : InGraph P F H) (light : TwoLight P)
    (hx : planeX F ≤ 25) (hy : planeY F = 1) (ha : 0 < planeA F)
    (ha' : planeA F ≤ 11000) (hb : 0 < planeB F) (on₀ : On g s P Γ)
    (hprice : PointPrice (pair g s) Γ μ) (hμ : 0 ≤ μ) (hr : μ*150 ≤ 1/10)
    (hc₀ : 0 < c) (hc : c ≤ τ)
    (U : ℕ → System) (hU : ∀ n, U n ≤ bin (tray F A B d₀ w₀) 0 0)
    (hon : ∀ n, ∀ v ∈ U n, ∀ z ∈ Γ, WOrd (jetWeights τ c c) (point g s z) v (n+1))
    (hend : bin (tray F A B d₀ w₀) I₀ 0 = ⊥) (b : ℕ → ℕ → ℕ → ℚ)
    (hpay : ∀ i < I₀, WidePricing (tray F A B d₀ w₀) i τ c c cut p7000 M R₀ μ (b i)) (H₀ : ℕ)
    (hsurplus : bill (tray F A B d₀ w₀) τ c c cut I₀ R₀ b < ∑ n ∈ range H₀, (finrank Ω (U n):ℚ)) :
    Γ.card < M + 10000*p7000*planeB F := by
  obtain ⟨G,law⟩ := make_law l graph (by omega)
  letI : Fact (Irreducible (plane F)) := ⟨law.irred⟩
  let ok (z : K) := Regular F (jetH H) (botH H) (point g s z)
  let good := Γ.filter ok
  let bad := Γ.filter fun z => ¬ok z
  have hbad' := wide_bad hprice hμ hr (show bad ⊆ Γ from filter_subset _ _) l graph
    law light (fun z hz => on₀ z (mem_filter.mp hz).1) (fun z hz => (mem_filter.mp hz).2) hx hy ha ha' hb
  have hbad : bad.card ≤ 10000*p7000*planeB F := by exact_mod_cast hbad'
  have hcount : good.card + bad.card = Γ.card := card_filter_add_card_filter_not ok
  by_contra! hh
  obtain ⟨Δ,hsub,hcard⟩ := exists_subset_card_eq (show M ≤ good.card by omega)
  have hΓ : Δ ⊆ Γ := hsub.trans (filter_subset _ _)
  have hok (z : K) (hz : z ∈ Δ) : Regular F (jetH H) (botH H) (point g s z) :=
    (mem_filter.mp (hsub hz)).2
  apply hsurplus.not_ge
  exact wide_total (Z₅:=point g s) (Y₂:=pair g s) (p:=p7000) law l graph
    hok hc₀ hc (fun z _ => seeds_eq g s z)
    (fun z _ => rfl) (pair_injective g s).injOn (restrict_price hprice hΓ) hμ U hU
    (fun n v hv z hz => hon n v hv z (hΓ hz)) hend b (by rw [hcard];exact hpay) H₀
end Sextic


namespace Sextic
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable {P : Ideal R} {F : R} {H : Raw} {g : Decoders} {s : K} {Γ U₀ : Finset K}
variable {d A B τ h c d₀ w₀ cut R₀ I₀ M S J : ℕ} {μ : ℚ}
variable {r : I → K} {B₀ V : Polynomial K} {f : Decoders} {a : ℕ}

/-- A single uniform lift and the diagonal rank inequality supply all weighted
sections needed by the two-variable estimate. -/
theorem wide_count (l : PlaneLaw P F d) (graph : InGraph P F H) (light : TwoLight P)
    (hx : planeX F ≤ 25) (hy : planeY F = 1) (ha : 0 < planeA F)
    (ha' : planeA F ≤ 11000) (hb : 0 < planeB F) (on₀ : On g s P Γ)
    (hprice : PointPrice (pair g s) Γ μ) (hμ : 0 ≤ μ) (hr : μ*150 ≤ 1/10)
    (hs : Γ ⊆ U₀) (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178305 ≤ (marks r (g z)).card)
    (he : (a+1004 ≤ B₀.natDegree ∧ 1004 ≤ B₀.natDegree+a) ∧ h ≤ B₀.natDegree+a ∧ B₀.natDegree ≤ a+h) (hlift : HasMixedLift g s U₀ h τ c)
    (fit : Mixed.Fits S d₀ w₀ J h) (ht : 2*h ≤ c) (hA : 0 < A) (hB : 0 < B)
    (hi : d₀ < planeX F*I₀ ∨ w₀ < I₀ ∨ A ≤ planeA F*I₀ ∨ B ≤ planeB F*I₀)
    (b : ℕ → ℕ → ℕ → ℚ)
    (hpay : ∀ i < I₀, WidePricing (tray F A B d₀ w₀) i τ c c cut p7000 M R₀ μ (b i))
    (hsurplus : 36 * bill (tray F A B d₀ w₀) τ c c cut I₀ R₀ b <
      (principal S d₀ w₀ J (A-1) (B-1) h:ℚ)) :
    Γ.card < M + 10000*p7000*planeB F := by
  obtain ⟨nh,U,u⟩ := obtain_uniform (A-1) (B-1) ch agree he hlift fit ht
  have hh := fit.low
  refine wide_bound l graph light hx hy ha ha' hb on₀ hprice hμ hr (by omega) u.cap
    (bundle g s U₀ A B d₀ w₀ τ c c) (fun _ => bundle_box_six F hA hB)
    (fun _ _ hv _ hz => bundle_contact _ hv _ (hs hz)) ?_ b hpay (altitude S d₀ w₀ nh) ?_
  · apply bin_empty
    simpa only [tray,hy,one_mul,mul_zero,add_zero] using hi
  · exact lt_of_mul_lt_mul_left (hsurplus.trans_le u.sum_rank) (by norm_num)
end Sextic
namespace Sextic.High
structure Page where
  x : ℕ
  D : ℕ
  W : ℕ
  B : ℕ
  lo : ℕ
  hi : ℕ
  M : ℕ
  top : ℕ
  τ : ℕ
  c : ℕ
  cut : ℕ
  step : ℕ
  di : ℕ
  dj : ℕ
  stop : ℕ

namespace Page
def reject : ℕ := 1000000000000000000000000000000000000000000
def divUp (x y : ℕ) := (x+y-1)/y
def stampTest (a : Page) (D T m l : ℕ) : Bool :=
  let q := divUp ((9961+quoteHeight71 a.top)*1000*D*(1024^2-l^2)*10000) (129*2130706433*m*1024^2)
  let y := 10000-q
  let K := max 8900 (divUp (10000*(4000*10000+4001*y)) (y^2))
  let target := a.M*m*m*1000*1024^2
  let cross := D*T*(1024-l)
  let edge := (T+1)*m*1000*1024^2
  decide (D < 2130706433) && decide (l ≤ 1024) && decide (q < 10000) &&
    ((decide (cross*(K*1024+2000*l)+edge < target) ||
      decide (cross*(K*1024+1127*l)+3*edge < target)) ||
     decide (q ≤ 680 ∧ 0 < l ∧ cross*(8900*1024^2+1000*l^2)+3*edge*1024 <
       target*1024+cross*(5200*l*1024)))

def slot (a : Page) (i j m δ l : ℕ) : ℕ :=
  let x := a.D-a.x*i-j
  let y := a.W-i-2*j
  let g := y+(δ-j)
  let D := x+(a.x-1)*g
  let T := a.B+a.hi*(g-i)-a.lo*(i-g)
  if stampTest a D T (a.cut+m+1) l then
    if l = 0 then 0 else D*T*l*l+(T+1)*1024^2
  else reject

/-- The next 11-bit angle is explicit or predicted from the previous two.
Correctness uses the checked angle at each slot independently. -/
def advance (z prior : ℕ) : ℕ :=
  let w := z/2048
  if w = 1 then 1 else
    let u := w%8
    if u = 7 then w/8 else
      (w/8)*2048 + (if u = 6 then 0 else 2*(z%2048)+1-prior-u)

def scan (a : Page) (i j : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,_ => reject
  | n+1,m,z,prior =>
    let cap := min (a.D-a.x*i) ((a.W-i)/2)-j
    if z = 1 then slot a i j m cap 0
    else
      let δ := min cap ((a.τ*(m+a.step)-1)/a.c)
      a.step*slot a i j m δ (z%2048) + scan a i j n (m+a.step) (advance z prior) (z%2048)

def row (a : Page) (i : ℕ) : ℕ → List ℕ → ℕ
  | j,[] => if min (a.D-a.x*i) ((a.W-i)/2) < j then 0 else reject
  | j,z::zs =>
    let nx := min a.di (a.stop-i)
    let ny := min a.dj (min (a.D-a.x*i) ((a.W-i)/2)+1-j)
    a.scan i j 144 0 z 0*nx*ny+a.row i (j+a.dj) zs
def rows (a : Page) : ℕ → List (List ℕ) → ℕ
  | _,[] => 0
  | i,z::zs => a.row i 0 z + a.rows (i+a.di) zs

/-- A finite sequence of disjoint row checks. The geometric interpretation
is proved once in the pricing argument. -/
inductive Stamped (a : Page) : ℕ → ℕ → ℕ → Prop where
  | gather {i j v : ℕ} (w : List (List ℕ))
      (ht : a.rows i w ≤ v ∧ v < reject ∧ 0 < a.step ∧ i ≤ j ∧ j ≤ a.stop ∧ j ≤ i+a.di*w.length) :
      Stamped a i j v
  | append {i j k u v : ℕ} (l : Stamped a i j u) (r : Stamped a j k v) : Stamped a i k (u+v)
end Page


section
variable {i j i₀ j₀ k m τ c c₀ τ₀ p lo hi δ b g : ℕ} {q : Tray}

def reach (q : Tray) (i j δ : ℕ) :=
  q.room i-2*j+(δ-j)

def jetCap (q : Tray) (i j δ : ℕ) := q.depth i-j+(q.x-1)*reach q i j δ

private lemma subtract_le {a b c d : ℕ} (h : a ≤ b) (k : c ≤ d) : a-d ≤ b-c := by omega

theorem sizes_le (hy : q.y = 1) (hl : lo ≤ q.b) (hu : q.b ≤ hi)
    (ha : 0 < q.A) (ha' : q.A+q.a*(q.capW+q.capW/2) ≤ p) (hb : q.b*i < q.B)
    (hi₀ : i₀ ≤ i) (hj₀ : j₀ ≤ j) (hk : k ≤ limit q i) (hδ : k-j ≤ δ) :
    let r := Sextic.slot q i k j
    r 1 < p ∧ r 0 ≤ jetCap q i₀ j₀ δ ∧ r 1+p*r 2 ≤ p*tagCap q.B lo hi i₀ (reach q i₀ j₀ δ) := by
  have hw : q.room i ≤ q.room i₀ :=
    Nat.sub_le_sub_left (Nat.mul_le_mul_left q.y hi₀) q.capW
  have hd : q.depth i ≤ q.depth i₀ :=
    Nat.sub_le_sub_left (Nat.mul_le_mul_left q.x hi₀) q.capD
  let g := q.room i-2*j+(k-j-j)
  have hg : g ≤ reach q i₀ j₀ δ := by
    unfold g reach
    omega
  have hg' : g ≤ q.capW+q.capW/2 := by
    have hw' : q.room i ≤ q.capW := Nat.sub_le _ _
    unfold limit at hk; unfold g; omega
  have hc := Nat.mul_le_mul_left q.a hg'
  have ht := tag_le hl hu hi₀ hb hg
  have hr : q.left i+q.a*g < p := by unfold Tray.left;omega
  simp only [Sextic.slot,Gen.dims,widths,hy,one_mul,tsub_self,zero_mul,add_zero,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Matrix.cons_val_fin_one]
  have east (x v : ℕ) : v+x*(k-j-j)+x*(q.room i-2*j) = v+x*g := by unfold g; ring
  have north : q.depth i-j+(q.x-1)*(k-j-j)+(q.x-1)*(q.room i-2*j) =
      q.depth i-j+(q.x-1)*g := east _ _
  rw [north,east q.a,east q.b]
  refine ⟨hr,?_,?_⟩
  · exact Nat.add_le_add (subtract_le hd hj₀) (Nat.mul_le_mul_left _ hg)
  change q.left i+q.a*g+p*(q.right i+q.b*g) ≤ _
  refine le_trans ?_ (Nat.mul_le_mul_left p ht)
  rw [Nat.mul_succ]
  unfold Tray.right
  omega


end
section
variable {i j m n τ c c₀ τ₀ p lo hi δ cut M R₀ h : ℕ} {q : Tray} {μ : ℚ}

def Covers (q : Tray) (lo hi τ₀ c₀ cut p M h i j m v : ℕ) : Prop :=
  ∃ i₀ j₀ m₀ δ l u K : ℕ, i₀ ≤ i ∧ j₀ ≤ j ∧ m₀ ≤ m ∧
    (shift τ₀ c₀ m ≤ δ ∨ limit q i₀-j₀ ≤ δ) ∧
    let d := jetCap q i₀ j₀ δ
    let e := tagCap q.B lo hi i₀ (reach q i₀ j₀ δ)
    Stamp d e (cut+m₀+1) M p h l u K ∧ units d e l ≤ v

theorem of_cells (hy : q.y = 1) (hl : lo ≤ q.b) (hu : q.b ≤ hi)
    (ha : 0 < q.A) (ha' : q.A+q.a*(q.capW+q.capW/2) ≤ p) (hb : q.b*i < q.B)
    (hc₀ : 0 < c₀) (hc : 0 < c) (ht : τ*c₀ ≤ τ₀*c)
    (hm : 0 ≤ μ) (hr : μ ≤ rate p h) (b : ℕ → ℕ → ℕ)
    (hcell : ∀ j ≤ limit q i, ∀ m, Covers q lo hi τ₀ c₀ cut p M h i j m
      (if m < R₀ then b j m else 0)) :
    WideTable q i τ c cut p (p*M) R₀ μ (fun j m => quoteUnits p (b j m)) := by
  refine ⟨fun _ _ _ _ => by unfold quoteUnits;positivity,?_⟩
  intro j k m hj hk hcost
  obtain ⟨i₀,j₀,m₀,δ,l,u,K,hi₀,hj₀,hm₀,hδ,a,hv⟩ := hcell j (hj.trans hk) m
  have hs : k-j ≤ δ := by
    rcases hδ with hδ|hδ
    · exact (shift_le ht hc hc₀ hcost).trans hδ
    · have hd : q.depth i ≤ q.depth i₀ :=
        Nat.sub_le_sub_left (Nat.mul_le_mul_left q.x hi₀) q.capD
      have hw : q.room i ≤ q.room i₀ :=
        Nat.sub_le_sub_left (Nat.mul_le_mul_left q.y hi₀) q.capW
      have hx : limit q i ≤ limit q i₀ := min_le_min hd (Nat.div_le_div_right hw)
      omega
  obtain ⟨hA,hD,hE⟩ := sizes_le hy hl hu ha ha' hb hi₀ hj₀ hk hs
  refine ⟨hA,?_⟩
  obtain ⟨u',s',hu',hl',ha'',hc',hpay⟩ :=
    a.voucher.apply (Nat.succ_le_succ (Nat.add_le_add_left hm₀ cut)) hD hE hm hr
  refine ⟨u',s',hu',hl',ha'',hc',hpay.trans ?_⟩
  have h₁ := Nat.cast_le (α:=ℚ) |>.mpr hv
  have h₂ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg p))
    (by norm_num : (0:ℚ) ≤ 1024^2)
  by_cases hh : m < R₀
  · simpa [hh,quoteUnits] using h₂
  simpa [hh] using h₂



end
namespace Page
open Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry ProximityPrize.Benchmark
open scoped Classical
variable {a : Page} {q : Tray} {D T m l i j i₀ j₀ n δ : ℕ}

theorem divUp_mul (x y : ℕ) (hy : 0 < y) : x ≤ divUp x y * y := by
  unfold divUp
  have h := (Nat.div_lt_iff_lt_mul hy).mp (Nat.lt_succ_self ((x+y-1)/y))
  rw [Nat.succ_mul] at h
  omega

theorem stamp_ok (hm : 0 < m) (ht : a.stampTest D T m l = true) :
    ∃ q K : ℕ, Stamp D T m a.M p7000 a.top l q K := by
  let q := divUp ((9961+quoteHeight71 a.top)*1000*D*(1024^2-l^2)*10000) (129*2130706433*m*1024^2)
  let y := 10000-q
  let K := max 8900 (divUp (10000*(4000*10000+4001*y)) (y^2))
  simp only [stampTest,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨hd,hl⟩,hq⟩,ht⟩ := ht
  refine ⟨q,K,hm,hd,hl,hq,le_max_left _ _,?_,?_,?_⟩
  · have hy : 0 < y := Nat.sub_pos_of_lt hq
    exact le_trans (divUp_mul _ (y^2) (by positivity)) (Nat.mul_le_mul_right _ (le_max_right _ _))
  · have hx := divUp_mul ((9961+quoteHeight71 a.top)*1000*D*(1024^2-l^2)*10000)
      (129*2130706433*m*1024^2) (by positivity)
    change _ ≤ q*129*2130706433*m*1024^2
    simpa only [q,mul_assoc] using hx
  · rcases ht with (h|h)|h
    · exact Or.inl (Or.inl h)
    · left
      right
      change D*T*(1024-l)*(K*1024+1127*l)+3*((T+1)*m*1000*1024^2) < a.M*m*m*1000*1024^2 at h
      linarith only [h]
    · exact Or.inr h

structure Matches (a : Page) (q : Tray) : Prop where
  six : q.x = a.x
  linear : q.y = 1
  total : q.capD = a.D
  room : q.capW = a.W
  tags : q.B = a.B

def cap (a : Page) (i : ℕ) := min (a.D-a.x*i) ((a.W-i)/2)
theorem Matches.max (h : a.Matches q) (i : ℕ) : limit q i = a.cap i := by
  simp only [limit,cap,Tray.depth,Tray.room,h.six,h.linear,h.total,h.room,one_mul]

def paysAt (a : Page) (q : Tray) (i j n v : ℕ) :=
  Covers q a.lo a.hi a.τ a.c a.cut p7000 a.M a.top i j n v

theorem slot_ok (h : a.Matches q) (hi : i₀ ≤ i) (hj : j₀ ≤ j) (hm : m ≤ n)
    (hd : δ ≤ a.cap i₀-j₀) (hd' : shift a.τ a.c n ≤ δ ∨ a.cap i₀-j₀ ≤ δ)
    (ht : a.slot i₀ j₀ m δ l < reject) :
    a.paysAt q i j n (a.slot i₀ j₀ m δ l) := by
  let x := a.D-a.x*i₀-j₀
  let y := a.W-i₀-2*j₀
  let g := y+(δ-j₀)
  let D := x+(a.x-1)*g
  let T := a.B+a.hi*(g-i₀)-a.lo*(i₀-g)
  have hx : reach q i₀ j₀ δ = g := by
    simp only [reach,Tray.room,h.room,h.linear,one_mul]
    rfl
  have hy : jetCap q i₀ j₀ δ = D := by rw [jetCap,hx,Tray.depth,h.total,h.six]
  have hz : tagCap q.B a.lo a.hi i₀ (reach q i₀ j₀ δ) = T := by rw [hx,h.tags];rfl
  have ht' : a.stampTest D T (a.cut+m+1) l = true := by
    change (if a.stampTest D T (a.cut+m+1) l then units D T l else reject) < reject at ht
    split at ht
    · assumption
    exact False.elim ((lt_irrefl reject) ht)
  obtain ⟨u,K,hs⟩ := stamp_ok (Nat.succ_pos _) ht'
  refine ⟨i₀,j₀,m,δ,l,u,K,hi,hj,hm,by rw [h.max];exact hd',?_⟩
  dsimp only
  rw [hy,hz]
  refine ⟨hs,?_⟩
  change units D T l ≤ if a.stampTest D T (a.cut+m+1) l then units D T l else reject
  rw [ite_eq_left ht']

end Page

namespace Page
open Finset
open scoped Classical
variable {a : Page} {q : Tray} {i j i₀ j₀ m n u v : ℕ}
def length (a : Page) := 144*a.step
def Paid (a : Page) (q : Tray) (i j m v : ℕ) : Prop :=
  ∃ b : ℕ → ℕ, (∑ k ∈ range a.length, b k) ≤ v ∧
    ∀ k, m ≤ k → a.paysAt q i j k (if k < a.length then b k else 0)

theorem paysAt.mono (h : a.paysAt q i j n u) (hu : u ≤ v) : a.paysAt q i j n v := by
  obtain ⟨x,y,r,δ,l,z,K,hx,hy,hr,hδ,hz,hv⟩ := h
  exact ⟨x,y,r,δ,l,z,K,hx,hy,hr,hδ,hz,hv.trans hu⟩

theorem Paid.extend (h : a.Paid q i j (m+a.step) v) (hm : m+a.step ≤ a.length)
    (hs : ∀ k, m ≤ k → k < m+a.step → a.paysAt q i j k u) :
    a.Paid q i j m (a.step*u+v) := by
  obtain ⟨b,hb,hd⟩ := h
  let r := fun k => if k ∈ Ico m (m+a.step) then u else 0
  refine ⟨fun k => r k+b k,?_,?_⟩
  · rw [sum_add_distrib]
    refine Nat.add_le_add ?_ hb
    unfold r
    rw [← sum_filter]
    have hx : (range a.length).filter (fun k => k ∈ Ico m (m+a.step)) = Ico m (m+a.step) := by
      ext k
      simp only [mem_filter,mem_range,mem_Ico]
      omega
    rw [hx,sum_const,Nat.card_Ico,smul_eq_mul,Nat.add_sub_cancel_left]
  intro k hk
  by_cases h : k < m+a.step
  · rw [ite_eq_left (h.trans_le hm)]
    apply (hs k hk h).mono
    dsimp only [r]
    rw [ite_eq_left (mem_Ico.mpr ⟨hk,h⟩)]
    omega
  refine (hd k (by omega)).mono ?_
  split
  · exact Nat.le_add_left _ _
  · exact le_rfl

theorem scan_ok (h : a.Matches q) (hi : i₀ ≤ i) (hj : j₀ ≤ j) (ha : 0 < a.step)
    (f m z prior : ℕ) (hm : m+f*a.step ≤ a.length)
    (ht : a.scan i₀ j₀ f m z prior < reject) :
    a.Paid q i j m (a.scan i₀ j₀ f m z prior) := by
  induction f generalizing m z prior with
  | zero => rw [scan] at ht;exact False.elim ((lt_irrefl _) ht)
  | succ f ih =>
    let t := a.cap i₀-j₀
    let δ := min t ((a.τ*(m+a.step)-1)/a.c)
    rw [scan] at ht ⊢
    by_cases hz : z = 1
    · simp only [hz,ite_true] at ht ⊢
      refine ⟨fun _ => 0,by simp,?_⟩
      intro k hk
      simp only [ite_self]
      have hy := slot_ok h hi hj hk (le_rfl : t ≤ a.cap i₀-j₀) (Or.inr le_rfl) ht
      have he : a.slot i₀ j₀ m t 0 = 0 := by
        change a.slot i₀ j₀ m t 0 < reject at ht
        simp only [slot,ite_true] at ht ⊢
        split at ht
        next hx => simp only [hx,ite_true]
        exact False.elim ((lt_irrefl _) ht)
      rwa [he] at hy
    · simp only [hz,ite_false] at ht ⊢
      rw [Nat.succ_mul] at hm
      have hs : a.slot i₀ j₀ m δ (z%2048) < reject :=
        lt_of_le_of_lt (Nat.le_mul_of_pos_left _ ha) ((Nat.le_add_right _ _).trans_lt ht)
      refine Paid.extend (ih (m+a.step) (advance z prior) (z%2048) (by omega) ((Nat.le_add_left _ _).trans_lt ht))
        (by omega) ?_
      intro k hk hk'
      refine slot_ok h hi hj hk (min_le_left _ _) ?_ hs
      have hh : shift a.τ a.c k ≤ (a.τ*(m+a.step)-1)/a.c :=
        Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.mul_le_mul_left a.τ hk') _)
      unfold cap
      omega
end Page

namespace Page
open Finset
open scoped Classical
variable {a : Page} {q : Tray} {i j x m v : ℕ}

def least (a : Page) (q : Tray) (i j : ℕ) :=
  sInf {v | a.Paid q i j 0 v ∨ reject ≤ v}

theorem least_paid (h : a.least q i j < reject) : a.Paid q i j 0 (a.least q i j) := by
  have hne : {v | a.Paid q i j 0 v ∨ reject ≤ v}.Nonempty := ⟨reject,Or.inr le_rfl⟩
  exact (show a.Paid q i j 0 (a.least q i j) ∨ reject ≤ a.least q i j from
    Nat.sInf_mem hne).resolve_right h.not_ge

theorem least_le (h : a.Matches q) (ha : 0 < a.step) (hi : i ≤ x) {y : ℕ} (hj : j ≤ y) (z : ℕ) :
    a.least q x y ≤ a.scan i j 144 0 z 0 := by
  apply Nat.sInf_le
  by_cases hn : a.scan i j 144 0 z 0 < reject
  · exact Or.inl (scan_ok h hi hj ha 144 0 z 0 (by unfold length;omega) hn)
  exact Or.inr (le_of_not_gt hn)

theorem take_part {n j r w u : ℕ} (f : ℕ → ℕ) (hn : n ≤ u)
    (h : ∀ y, j ≤ y → f y ≤ w) :
    ∑ y ∈ Ico j n, f y ≤ w * min r (u-j) + ∑ y ∈ Ico (j+r) n, f y := by
  by_cases hj : j ≤ n
  · let b := min (j+r) n
    have hb : j ≤ b := le_min (Nat.le_add_right _ _) hj
    have hc : b ≤ n := min_le_right _ _
    rw [← sum_Ico_consecutive _ hb hc]
    apply Nat.add_le_add
    · calc
        _ ≤ ∑ _ ∈ Ico j b, w := sum_le_sum fun _ hy => h _ (mem_Ico.mp hy).1
        _ = w*(b-j) := by rw [sum_const,Nat.card_Ico,smul_eq_mul,mul_comm]
        _ ≤ _ := Nat.mul_le_mul_left w (by unfold b; omega)
    · by_cases ht : j+r ≤ n
      · simp [b,min_eq_left ht]
      simp [b,min_eq_right (le_of_not_ge ht)]
  · rw [Ico_eq_empty_of_le (by omega : n ≤ j),sum_empty]
    exact Nat.zero_le _

theorem cap_le (a : Page) (hi : i ≤ x) : a.cap x ≤ a.cap i := by
  have hm := Nat.mul_le_mul_left a.x hi; unfold cap; omega

theorem row_ok (h : a.Matches q) (ha : 0 < a.step) (hi : i ≤ x) (w : List ℕ) (j : ℕ)
    (hr : a.row i j w < reject) :
    (∑ y ∈ Ico j (a.cap x+1), a.least q x y) * min a.di (a.stop-i) ≤ a.row i j w := by
  induction w generalizing j with
  | nil =>
    rw [row] at hr ⊢
    split at hr
    next hh =>
      have hx : a.cap i < j := hh
      rw [Ico_eq_empty_of_le (Nat.succ_le_of_lt ((cap_le a hi).trans_lt hx)),sum_empty,zero_mul]
      exact Nat.zero_le _
    exact False.elim ((lt_irrefl _) hr)
  | cons z zs ih =>
    rw [row] at hr ⊢
    have hh := take_part (r:=a.dj) (a.least q x) (Nat.succ_le_succ (cap_le a hi))
      (fun y hy => least_le h ha hi (j:=j) hy z)
    refine le_trans (Nat.mul_le_mul_right _ hh) ?_
    rw [Nat.add_mul]
    exact Nat.add_le_add (by unfold cap;apply le_of_eq;ring)
      (ih _ ((Nat.le_add_left _ _).trans_lt hr))

end Page

namespace Page
open Finset
open scoped Classical
variable {a : Page} {q : Tray} {i j k u v : ℕ}
def line (a : Page) (q : Tray) (i : ℕ) := ∑ y ∈ range (a.cap i+1), a.least q i y

theorem line_ok (h : a.Matches q) (ha : 0 < a.step) (w : List ℕ) (i : ℕ)
    (hr : a.row i 0 w < reject) :
    ∑ x ∈ Ico i (min a.stop (i+a.di)), a.line q x ≤ a.row i 0 w := by
  let n := min a.di (a.stop-i)
  have hn : #(Ico i (min a.stop (i+a.di))) = n := by rw [Nat.card_Ico];unfold n;omega
  by_cases h₀ : n = 0
  · rw [card_eq_zero.mp (hn.trans h₀),sum_empty];exact Nat.zero_le _
  apply le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero h₀)
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ _ ∈ Ico i (min a.stop (i+a.di)), a.row i 0 w := by
      apply sum_le_sum
      intro x hx
      have hh := row_ok h ha (mem_Ico.mp hx).1 w 0 hr
      have he : Ico 0 (a.cap x+1) = range (a.cap x+1) := by ext;simp
      rw [he] at hh
      exact hh
    _ = _ := by rw [sum_const,hn,smul_eq_mul,mul_comm]

theorem rows_ok (h : a.Matches q) (ha : 0 < a.step) (w : List (List ℕ)) (i : ℕ)
    (hr : a.rows i w < reject) :
    ∑ x ∈ Ico i (min a.stop (i+a.di*w.length)), a.line q x ≤ a.rows i w := by
  induction w generalizing i with
  | nil =>
    rw [List.length_nil,mul_zero,add_zero,Ico_eq_empty_of_le (min_le_right _ _),sum_empty]
    exact Nat.zero_le _
  | cons w ws ih =>
    rw [rows] at hr ⊢
    have h₁ := line_ok h ha w i ((Nat.le_add_right _ _).trans_lt hr)
    have h₂ := ih (i+a.di) ((Nat.le_add_left _ _).trans_lt hr)
    rw [List.length_cons,Nat.mul_succ,show i+(a.di*ws.length+a.di)=i+a.di+a.di*ws.length by omega]
    by_cases ht : i+a.di ≤ a.stop
    · rw [min_eq_right ht] at h₁
      rw [← sum_Ico_consecutive _ (Nat.le_add_right i a.di) (le_min ht (Nat.le_add_right _ _))]
      exact Nat.add_le_add h₁ h₂
    · rw [min_eq_left (by omega : a.stop ≤ i+a.di+a.di*ws.length)]
      rw [min_eq_left (by omega : a.stop ≤ i+a.di)] at h₁
      exact h₁.trans (Nat.le_add_right _ _)

def Audit (a : Page) (i j v : ℕ) : Prop :=
  i ≤ j ∧ ∀ q, a.Matches q → ∑ x ∈ Ico i j, a.line q x ≤ v

theorem gather (w : List (List ℕ))
    (ht : a.rows i w ≤ v ∧ v < reject ∧ 0 < a.step ∧ i ≤ j ∧ j ≤ a.stop ∧ j ≤ i+a.di*w.length) :
    a.Audit i j v := by
  obtain ⟨h,hv,ha,hij,hj,hk⟩ := ht
  refine ⟨hij,fun q hq => le_trans ?_ ((rows_ok hq ha w i (h.trans_lt hv)).trans h)⟩
  apply sum_le_sum_of_subset
  intro x hx
  simp only [mem_Ico,lt_min_iff] at hx ⊢
  omega

theorem Audit.append (h : a.Audit i j u) (h' : a.Audit j k v) : a.Audit i k (u+v) := by
  refine ⟨h.1.trans h'.1,fun q hq => ?_⟩
  rw [← sum_Ico_consecutive _ h.1 h'.1]
  exact Nat.add_le_add (h.2 q hq) (h'.2 q hq)

theorem Stamped.audit (h : a.Stamped i j v) : a.Audit i j v := by
  induction h with
  | gather w ht => exact Page.gather w ht
  | append _ _ hl hr => exact hl.append hr

end Page

namespace Page
open Finset
open scoped Classical
variable {a : Page} {q : Tray} {i j k u v I₀ : ℕ}

theorem Audit.afford (h : a.Audit 0 a.stop v) (hv : v < reject)
    (hq : a.Matches q) (hi : I₀ ≤ a.stop) :
    ∃ b : ℕ → ℕ → ℕ → ℕ, sumUnits q I₀ a.length b ≤ v ∧
      ∀ i < I₀, ∀ j ≤ limit q i, ∀ m, a.paysAt q i j m (if m < a.length then b i j m else 0) := by
  have hh : ∑ x ∈ range I₀, a.line q x ≤ v := by
    refine le_trans ?_ (h.2 q hq)
    apply sum_le_sum_of_subset
    intro x hx
    exact mem_Ico.mpr ⟨Nat.zero_le _,(mem_range.mp hx).trans_le hi⟩
  have paid (i : ℕ) (hi : i < I₀) (j : ℕ) (hj : j ≤ limit q i) :
      a.Paid q i j 0 (a.least q i j) := by
    rw [hq.max] at hj
    have hx : a.line q i ≤ ∑ x ∈ range I₀, a.line q x :=
      single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
    have hy : a.least q i j ≤ a.line q i :=
      single_le_sum (f:=a.least q i) (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hj))
    exact least_paid (hy.trans_lt (hx.trans_lt (hh.trans_lt hv)))
  unfold Paid at paid
  choose! b hb hc using paid
  refine ⟨b,?_,fun i hi j hj m => hc i hi j hj m (Nat.zero_le _)⟩
  apply le_trans _ hh
  apply sum_le_sum
  intro i hi
  unfold line
  rw [← hq.max]
  exact sum_le_sum fun j hj => hb i (mem_range.mp hi) j (Nat.le_of_lt_succ (mem_range.mp hj))

open Atlas71.Physical.Mixed Atlas71.Physical ProximityPrize.Benchmark

variable {h J S τ c fee : ℕ}
structure Within (a : Page) (q : Tray) (τ c I₀ fee : ℕ) : Prop where
  matchesTray : a.Matches q
  positive : 0 < q.A
  span : 0 < q.B
  char : q.capW < p7000
  budget : q.A+q.a*(q.capW+q.capW/2) ≤ p7000
  low : a.lo ≤ q.b
  high : q.b ≤ a.hi
  bound : I₀ ≤ a.stop
  active : ∀ i < I₀, q.b*i < q.B
  endBox : q.capD < q.x*I₀ ∨ q.capW < I₀ ∨ q.A ≤ q.a*I₀ ∨ q.B ≤ q.b*I₀
  steps : 0 < a.c
  motion : 0 < c
  ceiling : τ*a.c ≤ a.τ*c
  cost : p7000*a.M + 10000*p7000*q.b ≤ fee*10000000

def totalSix (a : Page) (q : Tray) (τ t c I₀ v : ℕ) :=
  1024^2*(t*driftSix q I₀+τ*a.cut*boxSix q 0 0+c*tailSix q)+6*τ*p7000*v


end Page

open ProximityPrize.Benchmark Atlas71.Physical Atlas71.Physical.Mixed

structure Receipt (q : Tray) (τ t c S J h cut I₀ R₀ M τ₀ c₀ lo hi top fee : ℕ)
    (b : ℕ → ℕ → ℕ → ℕ) : Prop where
  tag : 0 < q.A
  span : 0 < q.B
  char : q.capW < p7000
  budget : q.A+q.a*(q.capW+q.capW/2) ≤ p7000
  low : lo ≤ q.b
  high : q.b ≤ hi
  active : ∀ i < I₀, q.b*i < q.B
  endBox : q.capD < q.x*I₀ ∨ q.capW < I₀ ∨ q.A ≤ q.a*I₀ ∨ q.B ≤ q.b*I₀
  steps : 0 < c₀
  motion : 0 < c
  ceiling : τ*c₀ ≤ τ₀*c
  cost : p7000*M + 10000*p7000*q.b ≤ fee*10000000
  cover : ∀ i < I₀, ∀ j ≤ limit q i, ∀ m, Covers q lo hi τ₀ c₀ cut p7000 M top i j m
    (if m < R₀ then b i j m else 0)
  surplus : 36 * (spending q τ t c cut p7000 I₀ R₀ b:ℤ) <
    6*1024^2 * principal S q.capD q.capW J (q.A-1) (q.B-1) h

variable {a : Page} {q : Tray} {h J S τ c fee I₀ v : ℕ}
theorem fromAudit (ok : a.Audit 0 a.stop v) (hv : v < Page.reject) (fit : a.Within q τ c I₀ fee)
    (hs : 36*(a.totalSix q τ c c I₀ v:ℤ) <
      6*1024^2*Atlas71.Physical.Mixed.principal S q.capD q.capW J (q.A-1) (q.B-1) h) :
    ∃ b, Receipt q τ c c S J h a.cut I₀ a.length a.M a.τ a.c a.lo a.hi a.top fee b := by
  obtain ⟨b,hb,hc⟩ := ok.afford hv fit.matchesTray fit.bound
  refine ⟨b,fit.positive,fit.span,fit.char,fit.budget,fit.low,fit.high,fit.active,fit.endBox,
    fit.steps,fit.motion,fit.ceiling,fit.cost,hc,?_⟩
  have hh : spending q τ c c a.cut p7000 I₀ a.length b ≤ a.totalSix q τ c c I₀ v :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ hb) _
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hh) (by decide)) hs

open Iris71.Geo.Radial.Quintic (drift depthTail blocks_eq)
open Finset ProximityPrize.Benchmark Atlas71.Physical.Mixed.Numeric
open Atlas71.Physical
open scoped Classical

structure Book where
  p : Page
  x : Stock
  J : ℕ
  A : ℕ
  al : ℕ
  ah : ℕ
  lo : ℕ
  simple : ℕ
  save : ℕ
  fee : ℕ
  F : ℕ
  tailCount : ℕ
  V : ℕ

namespace Book
def rail (r : Book) (b : ℕ) := min r.p.stop ((r.p.B-1)/b+1)
def panel (r : Book) (a b : ℕ) : Tray := ⟨r.p.x,1,a,b,r.A,r.p.B,r.p.D,r.p.W⟩
def tangent (h m : ℕ) := 47275+h-2*m
def breadth (r : Book) (h : ℕ) := 3*(h-r.save)
def full (r : Book) := jets6 (r.p.D+1) (r.p.W+1)*r.A*r.p.B
def tail (r : Book) := r.tailCount*r.A*r.p.B
def margin (r : Book) (h : ℤ) : ℤ :=
  let y : ℤ := r.p.τ+h-r.lo
  let z : ℤ := r.p.c+3*(h-r.lo)
  6*1024^2*gross r.x r.J r.A r.p.B h -
    36*(1024^2*(z*r.F+y*r.p.cut*r.full+z*r.tail)+6*y*p7000*r.V)


def Ready (r : Book) : Prop :=
  r.x.D=r.p.D ∧ r.x.W=r.p.W ∧ 0<r.A ∧ 0<r.p.B ∧ 0<r.p.lo ∧
  r.p.W < p7000 ∧ r.A+r.ah*(r.p.W+r.p.W/2) ≤ p7000 ∧
  (r.p.D < r.p.x*r.p.stop ∨ r.p.W < r.p.stop ∨ r.p.B ≤ r.p.lo*r.p.stop) ∧
  r.p.c = 3*(r.lo-r.save) ∧ r.p.τ = 47275+r.lo-2*r.simple ∧
  0 < r.p.c ∧ r.p.c ≤ 3*r.p.τ ∧ 2*r.lo ≤ r.p.c ∧
  p7000*r.p.M+10000*p7000*r.p.hi ≤ r.fee*10000000 ∧
  970 ≤ r.lo ∧ r.lo < r.p.top ∧ r.p.top ≤ 5526 ∧ r.simple ≤ r.lo ∧
  Mixed.altitude r.x.S r.p.D r.p.W r.p.top ≤ 6*K1.p ∧
  2*r.J ≤ r.p.W ∧ r.p.W+2*r.J ≤ r.p.D ∧ 2*r.x.S+8*r.J ≤ r.p.W+2*r.p.D ∧
  r.p.D*(131071+r.lo-2*r.lo) ≤ r.x.S*178305+r.p.W ∧
  r.V < Page.reject ∧ 0 < r.margin (max r.lo 1026 : ℕ) ∧ 0 < r.margin r.p.top ∧ 1026 < r.p.top ∧
  r.save = 0
instance (r : Book) : Decidable r.Ready := by unfold Ready;infer_instance

structure Checked (r : Book) : Prop where
  stock : r.x.Verified
  audit : r.p.Audit 0 r.p.stop r.V
  drift : Quintic.drift r.p.D r.p.W r.A r.p.B r.p.x r.al r.p.lo r.p.stop = r.F
  tails : depthTail r.p.D r.p.W = r.tailCount
  ready : r.Ready

variable {r : Book} {a b h m : ℕ}

theorem interpolate (r : Book) (l t h : ℤ) :
    (t-l)*r.margin h=(t-h)*r.margin l+(h-l)*r.margin t := by
  unfold margin gross Stock.bank
  ring

theorem profit (ok : r.Checked) (low : r.lo ≤ h) (cut : 1026 ≤ h) (high : h ≤ r.p.top) : 0 < r.margin h := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hlt,_,_,_,_,_,_,_,_,h₀,h₁,htop,_⟩ := ok.ready
  have hl : ((max r.lo 1026 : ℕ):ℤ) ≤ h := by exact_mod_cast (max_le low cut)
  have ht : (h:ℤ) ≤ r.p.top := by exact_mod_cast high
  have hl' : ((max r.lo 1026 : ℕ):ℤ) < r.p.top := by omega
  have hm := interpolate r (max r.lo 1026 : ℕ) r.p.top h
  have hh : 0 < ((r.p.top:ℤ)-((max r.lo 1026 : ℕ):ℤ))*r.margin h := by
    rw [hm]
    rcases lt_or_eq_of_le hl with h'|h'
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht) h₀.le) (mul_pos (sub_pos.mpr h') h₁)
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (h' ▸ hl')) h₀)
        (mul_nonneg (sub_nonneg.mpr hl) h₁.le)
  exact pos_of_mul_pos_right hh (sub_nonneg.mpr hl'.le)


theorem drift_le (ok : r.Checked) (ha : r.al ≤ a) (hb : r.p.lo ≤ b) :
    driftSix (r.panel a b) (r.rail b) ≤ r.F := by
  rw [← ok.drift,drift,blocks_eq]
  refine le_trans ?_ (sum_le_sum_of_subset (range_mono (min_le_left r.p.stop ((r.p.B-1)/b+1))))
  unfold driftSix
  apply sum_le_sum
  intro i _
  simp only [boxSix,panel,one_mul,Nat.sub_zero,mul_zero]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ ha) _))
    (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ hb) _)

theorem tail_eq (ok : r.Checked) (a b : ℕ) :
    tailSix (r.panel a b) = r.tail := by
  rw [tail,← ok.tails,depthTail,blocks_eq]
  simp only [tailSix,limit,Tray.depth,Tray.room,panel,boxSix,mul_zero,Nat.sub_zero,sum_mul]

end Book


namespace Book
open Finset ProximityPrize.Benchmark Atlas71.Physical.Mixed.Numeric
open Atlas71.Physical
open scoped Classical
variable {r : Book} {a b h m : ℕ}

structure Window (r : Book) (a b h m : ℕ) : Prop where
  low : r.lo ≤ h
  cutoff : 1026 ≤ h
  high : h ≤ r.p.top
  simple : r.simple ≤ m
  cap : m ≤ h
  tags : r.al ≤ a ∧ a ≤ r.ah ∧ r.p.lo ≤ b ∧ b ≤ r.p.hi

theorem fits (ok : r.Checked) (w : r.Window a b h m) : Mixed.Fits r.x.S r.p.D r.p.W r.J h := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hlo,_,htop,_,hh,hw,hd,hsize,hbase,_⟩ := ok.ready
  have low := w.low
  have high := w.high
  refine ⟨by omega,?_,hw,hd,hsize,?_,by omega⟩
  · apply le_trans _ hh
    unfold Mixed.altitude
    gcongr
  · exact le_trans (Nat.mul_le_mul_left _ (by omega)) hbase

theorem height (ok : r.Checked) (w : r.Window a b h m) :
    2*h ≤ r.breadth h ∧ tangent h m ≤ r.p.τ+(h-r.lo) ∧ r.breadth h = r.p.c+3*(h-r.lo) ∧
    tangent h m*r.p.c ≤ r.p.τ*r.breadth h := by
  obtain ⟨_,_,_,_,_,_,_,_,hc,hτ,hc₀,hs,hc',_,_,_,_,hm,_⟩ := ok.ready
  have low := w.low
  have hn := w.simple
  have hy : tangent h m ≤ r.p.τ+(h-r.lo) := by unfold tangent;omega
  have hz : r.breadth h = r.p.c+3*(h-r.lo) := by unfold breadth;omega
  refine ⟨by omega,hy,hz,?_⟩
  rw [hz]
  linarith only [Nat.mul_le_mul_right r.p.c hy,Nat.mul_le_mul_right (h-r.lo) hs]

theorem within (ok : r.Checked) (w : r.Window a b h m) :
    r.p.Within (r.panel a b) (tangent h m) (r.breadth h) (r.rail b) r.fee := by
  obtain ⟨_,_,ha,hB,hlo,hw,hmax,hcap,_,_,hc,_,_,hfee,_⟩ := ok.ready
  obtain ⟨_,ha',hb,hb'⟩ := w.tags
  have hp : 0 < b := hlo.trans_le hb
  have hz := height ok w
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,ha,hB,hw,?_,hb,hb',min_le_left _ _,?_,?_,hc,
    (by omega),hz.2.2.2,?_⟩
  · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ha') r.A) hmax
  · intro i hi
    change b*i < r.p.B
    have hu : i ≤ (r.p.B-1)/b := by unfold rail at hi;omega
    rw [mul_comm]
    have := (Nat.le_div_iff_mul_le hp).mp hu
    omega
  · simp only [panel]
    have hh := Nat.mul_le_mul_right r.p.stop hb
    have he : r.p.B-1 < ((r.p.B-1)/b+1)*b :=
      (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
    rw [mul_comm _ b] at he
    unfold rail
    rcases le_total r.p.stop ((r.p.B-1)/b+1) with h|h
    · rw [min_eq_left h];omega
    · rw [min_eq_right h];omega
  · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left (10000*p7000) hb') (p7000*r.p.M)) hfee

theorem cash (ok : r.Checked) (w : r.Window a b h m) :
    36*(r.p.totalSix (r.panel a b) (tangent h m) (r.breadth h) (r.breadth h) (r.rail b) r.V : ℤ) <
      6*1024^2*Mixed.principal r.x.S r.p.D r.p.W r.J (r.A-1) (r.p.B-1) h := by
  obtain ⟨hd,hw,ha,hB,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := ok.ready
  have hx := profit ok w.low w.cutoff w.high
  have hs := gross_le ok.stock r.J r.A r.p.B h ha hB (fits ok w).stop
  rw [hd,hw] at hs
  have hy := height ok w
  have low := w.low
  have hh : (r.p.totalSix (r.panel a b) (tangent h m) (r.breadth h) (r.breadth h) (r.rail b) r.V : ℤ) ≤
      1024^2*((r.p.c+3*((h:ℤ)-r.lo))*r.F+(r.p.τ+h-(r.lo:ℤ))*r.p.cut*r.full+
        (r.p.c+3*((h:ℤ)-r.lo))*r.tail)+6*(r.p.τ+h-(r.lo:ℤ))*p7000*r.V := by
    have h₁ : (tangent h m:ℤ) ≤ r.p.τ+h-(r.lo:ℤ) := by omega
    have h₂ : (r.breadth h:ℤ) = r.p.c+3*((h:ℤ)-r.lo) := by omega
    have h₃ := drift_le ok w.tags.1 w.tags.2.2.1
    have h₄ : boxSix (r.panel a b) 0 0 = r.full := by simp [panel,boxSix,full]
    rw [Page.totalSix,h₄,tail_eq ok]
    push_cast
    have h₅ : 0 ≤ (r.p.c:ℤ)+3*((h:ℤ)-r.lo) := by omega
    rw [h₂]
    gcongr
  unfold margin at hx
  dsimp only at hx
  linarith only [hh,hx,hs]

theorem produce (ok : r.Checked) (w : r.Window a b h m) :
    ∃ f, Receipt (r.panel a b) (tangent h m) (r.breadth h) (r.breadth h) r.x.S r.J h r.p.cut (r.rail b)
      r.p.length r.p.M r.p.τ r.p.c r.p.lo r.p.hi r.p.top r.fee f := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hv,_⟩ := ok.ready
  exact fromAudit ok.audit hv (within ok w) (cash ok w)



end Book
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable {P : Ideal R} {F : R} {H : Raw} {g : Decoders} {s : K} {Γ U₀ : Finset K}
variable {d A B τ h c d₀ w₀ cut R₀ I₀ M S J : ℕ} {μ : ℚ}
variable {r : I → K} {B₀ V : Polynomial K} {f : Decoders} {a : ℕ}

variable {τ₀ c₀ lo hi top fee : ℕ}
theorem subset_of_receipt (l : PlaneLaw P F d) (graph : InGraph P F H) (light : TwoLight P)
    (hx : planeX F ≤ 25) (hy : planeY F = 1) (ha : 0 < planeA F)
    (ha' : planeA F ≤ 11000) (hb : 0 < planeB F) (on₀ : On g s P Γ)
    (hprice : PointPrice (pair g s) Γ μ) (hμ : 0 ≤ μ) (hr : μ*150 ≤ 1/10)
    (hs : Γ ⊆ U₀) (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178305 ≤ (marks r (g z)).card)
    (he : (a+1004 ≤ B₀.natDegree ∧ 1004 ≤ B₀.natDegree+a) ∧ h ≤ B₀.natDegree+a ∧ B₀.natDegree ≤ a+h) (hlift : HasMixedLift g s U₀ h τ c)
    (fit : Mixed.Fits S d₀ w₀ J h) (ht : 2*h ≤ c)
    (b : ℕ → ℕ → ℕ → ℕ) (hprice' : μ ≤ rate p7000 top)
    (rc : Receipt (tray F A B d₀ w₀) τ c c S J h cut I₀ R₀ M τ₀ c₀ lo hi top fee b) :
    Γ.card < fee*10000000 := by
  have hc := rc.motion
  have hτ := hc.trans_le hlift.2.1
  refine lt_of_lt_of_le ?_ rc.cost
  refine wide_count l graph light hx hy ha ha' hb on₀ hprice hμ hr hs ch agree he hlift fit ht
    rc.tag rc.span rc.endBox (fun i j m => quoteUnits p7000 (b i j m)) ?_ (surplus rc.surplus)
  intro i hi'
  exact (of_cells (show (tray F A B d₀ w₀).y = 1 from hy) rc.low rc.high rc.tag rc.budget (rc.active i hi') rc.steps rc.motion rc.ceiling
    hμ hprice' (b i) (rc.cover i hi')).pricing hc hτ rc.char c


variable {book : Book} {m : ℕ}

/-- A verified chart applies to any polynomial in its whole tag and height interval. -/
theorem Book.label_bound (ok : book.Checked) (win : book.Window (planeA F) (planeB F) h m)
    (hx : planeX F = book.p.x) (hx' : planeX F ≤ 25) (hy : planeY F = 1) (ha : 0 < planeA F)
    (ha' : planeA F ≤ 11000) (hb : 0 < planeB F) (on₀ : On g s P Γ)
    (hprice : PointPrice (pair g s) Γ μ) (hμ : 0 ≤ μ) (hr : μ*150 ≤ 1/10)
    (hs : Γ ⊆ U₀) (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178305 ≤ (marks r (g z)).card)
    (he : (a+1004 ≤ B₀.natDegree ∧ 1004 ≤ B₀.natDegree+a) ∧ h ≤ B₀.natDegree+a ∧ B₀.natDegree ≤ a+h) (hlift : HasMixedLift g s U₀ h (Book.tangent h m) (book.breadth h))
    (l : PlaneLaw P F d) (graph : InGraph P F H) (light : TwoLight P)
    (hprice' : μ ≤ rate p7000 book.p.top) :
    Γ.card < book.fee*10000000 := by
  obtain ⟨b,hb'⟩ := Book.produce ok win
  have hf : tray F book.A book.p.B book.p.D book.p.W = book.panel (planeA F) (planeB F) := by
    simp only [tray,hx,hy,Book.panel]
  rw [← hf] at hb'
  exact subset_of_receipt l graph light hx' hy ha ha' hb on₀ hprice hμ hr hs ch agree he hlift
    (Book.fits ok win) (Book.height ok win).1 b hprice' hb'

open Atlas71.Physical.Mixed.Numeric
theorem tail88021 : Quintic.depthTail 88021 28892 = 443663901883923216 := by decide +kernel

def plan17 : Page := ⟨17,88021,28892,600000,1,8,28079674,1208,46967,3078,165,34,1295,3612,5178⟩
theorem audit17 : plan17.Stamped 0 5178 485560555712134229940012736 :=
  Page.Stamped.gather [[0xec05f877e40b988e7b7a43ea43ad7,0xec116ee7dba79,0x145139ea,0x20138e0],
[0x3b03de293921e6a3a0fe9a3abc,0x381a703a4e,0x103a79a0,0x83c],
[0x1d83371a9ca2fa8dba9d,0x716603a1b,0x21df941,0x1],
[0x3b021e253827fba78,0x7664cf9dc,0x8c3,0x1]] (by decide +kernel)
def b17 : Book := ⟨plan17,x88021_64474,4818,1653988432,1,11000,1026,667,0,6000000000,183891173436939008494344581395548,443663901883923216,485560555712134229940012736⟩
theorem c17 : b17.Checked := ⟨valid88021_64474,audit17.audit,by decide +kernel,tail88021,by decide +kernel⟩

def plan18 : Page := ⟨18,88021,28892,622000,1,8,28079674,1208,46967,3078,173,34,1223,3612,4891⟩
theorem audit18 : plan18.Stamped 0 4891 522808200439306393479036512 :=
  Page.Stamped.gather [[0xec0bf88ce4cb9a4e7ffa4eea5bad8,0x1d8387d7a74,0x8450f9e3,0x8d3],
[0x1db055e2e394ee707a1fe9c7abb,0x38a670ba4b,0x123b799c,0x835],
[0x3b019e1ff8e9e5b79e2e90fa9c,0x3b1861fa1a,0x2207942,0x1],
[0x1d820715dc8f7a823a7a,0x7644ff9e0,0x8cd,0x1]] (by decide +kernel)
def b18 : Book := ⟨plan18,x88021_64474,4818,1653988432,1,11000,1026,667,0,6000000000,180883936751307941241830041146048,443663901883923216,522808200439306393479036512⟩
theorem c18 : b18.Checked := ⟨valid88021_64474,audit18.audit,by decide +kernel,tail88021,by decide +kernel⟩

def plan19 : Page := ⟨19,88021,28892,662000,1,8,28079674,1208,46967,3078,185,34,1159,3612,4633⟩
theorem audit19 : plan19.Stamped 0 4633 554041753742527616379830240 :=
  Page.Stamped.gather [[0xed822f169ca4f35fd027aa4bad2,0x1d91a7bfa68,0x404f64ef9d3,0x8bd],
[0xec04386be343962e72fa22e9bfab6,0x38a66fba40,0x123a798f,0x823],
[0x3b034e2578f9e5fb9e9e90fa94,0x3b0661ba12,0x2213939,0x1],
[0xed82df185d19de833a74,0x70250f9db,0x200f8cc,0x1]] (by decide +kernel)
def b19 : Book := ⟨plan19,x88021_64474,4818,1653988432,1,11000,1026,667,0,6000000000,183151180367183531403392494264998,443663901883923216,554041753742527616379830240⟩
theorem c19 : b19.Checked := ⟨valid88021_64474,audit19.audit,by decide +kernel,tail88021,by decide +kernel⟩

def plan20 : Page := ⟨20,88021,28892,688000,1,8,28079674,1208,46967,3078,185,34,1101,3612,4402⟩
theorem audit20 : plan20.Stamped 0 4402 671075796961348541963779392 :=
  Page.Stamped.gather [[0x7603fc39f235cc2f3b7d1378a9fae2,0xec0b8833a80,0x8457f9f2,0x207b8e3],
[0xec10b89ae4c399de7d7a42ea23ac9,0x1d918783a5c,0x124539b3,0x855],
[0x1d8068e317948e6e3a13e98faad,0x38266b7a32,0x102e3966,0x1],
[0x76061c4871e9cb1f88d3a90,0x3b165cba01,0x2113904,0x1]] (by decide +kernel)
def b20 : Book := ⟨plan20,x88021_64474,4818,1653988432,1,11000,1026,667,0,6000000000,181500013440078117904350296744496,443663901883923216,671075796961348541963779392⟩
theorem c20 : b20.Checked := ⟨valid88021_64474,audit20.audit,by decide +kernel,tail88021,by decide +kernel⟩

def plan21 : Page := ⟨21,88021,28892,710000,1,8,28079674,1208,46967,3078,177,23,699,2890,4192⟩
theorem audit21 : plan21.Stamped 0 4192 697530294607925905433017584 :=
  Page.Stamped.gather [[0xed80e70a5c64f249cb5734de36dab3eb63aff,0xed81870e3d103e53f9ace7efa3fe9f3ac0,0x710526853a69,0x4945d39de,0x214b8de],
[0x3b6c0cf86be363932e5e7dae10b27af3,0x76c01f84ae492ef0e772997aae,0xe21267d3a4d,0x42ef64ff9af,0x87a],
[0x1db0097c42f1cfca0f311ce3771a8ceadfae5,0x76c07f941a6937a9a,0x1c896743a2e,0x408f4407979,0x1],
[0x76c032f143c7bf2a3cccfb2275ea8fad6,0x1db028a88d3a84,0x1c0946a3a0c,0x142e3938,0x1],
[0x1db006e440717dc8472c5cd5f3d7e25aea33ac6,0x3b00918863a6c,0x38865ef9e4,0x217f8ea,0x1],
[0xed80f7006ef23fcba737fea3be9cbab5,0x3b640b47e3a51,0x71251b9b6,0x889,0x1]] (by decide +kernel)
def b21 : Book := ⟨plan21,x88021_64474,4818,1653988432,1,11000,1026,667,0,6000000000,178980104427123648488572814145792,443663901883923216,697530294607925905433017584⟩
theorem c21 : b21.Checked := ⟨valid88021_64474,audit21.audit,by decide +kernel,tail88021,by decide +kernel⟩

def plan22 : Page := ⟨22,88021,28892,728000,1,8,28079674,1208,46967,3078,185,23,667,2890,4001⟩
theorem audit22 : plan22.Stamped 0 4001 737515196426761079893067616 :=
  Page.Stamped.gather [[0x1db605dc4cf1f1ca2f30be469a4b6bafd,0x76c0f387ce2ff909e57f9b8e80fa43e9f7ab9,0x7024b4837a60,0x4945af9d2,0x210f8cb],
[0x3b6021c22f14fc8672aded8d36b2faef,0x1db015e15b824d3981e763a22e98baa7,0xe21247bba45,0xa04df9a5,0x869],
[0x3b6c09b85de2d7919e58fdb1a6aebae1,0x76c0bb928a892ba94,0x1c434733a27,0x923f3970,0x1],
[0x76c01f70efc61f24fcb97b624a9fad2,0x76c00b825348c7a7f,0x1c42469ba06,0x122db932,0x1],
[0x76c02bf125c69726dcc17385e40a4bac2,0x1db2051885fa68,0x38865ef9e0,0x218b8e7,0x1],
[0x3b6c438f15dc76f28bcc9f3abda46e9ebab2,0x3b624a67e7a4e,0x4205279b5,0x88c,0x1]] (by decide +kernel)
def b22 : Book := ⟨plan22,x88021_64474,4818,1653988432,1,11000,1026,667,0,6000000000,175703570518831810415579604151026,443663901883923216,737515196426761079893067616⟩
theorem c22 : b22.Checked := ⟨valid88021_64474,audit22.audit,by decide +kernel,tail88021,by decide +kernel⟩

def plan23 : Page := ⟨23,88021,28892,728000,1,8,28079674,1208,46967,3078,185,23,638,2890,3828⟩
theorem audit23 : plan23.Stamped 0 3828 827235669895749089587855936 :=
  Page.Stamped.gather [[0x1db015e1f3d239cb2f353db6ca4ba3b09,0x76c02af127c6af25dcc7f3bbd0ffaa47ac3,0x7108b486fa6c,0x4925ef9e1,0x21578db],
[0x1db6057c5171ebca17315dd4d32b6bafd,0xed81870e1c59f1fdca9735fcfdf29e3ab3,0xe21247fba53,0x48452f9b6,0x87d],
[0x3b601dc21f16fc8b72b9ed7124b2faf0,0x1db009e12ba24a7976e73fa1ae973aa1,0xe249877fa37,0x8444f984,0x806],
[0x3b6c09385be313922e5a7dadb4aebae1,0x76c0879413490ba8e,0x1c4966efa18,0x1034794a,0x1],
[0x3b600f3875e34792fe5df9b5f5a8aa3ad1,0x1db205348a7a78,0x210664f9f5,0x12213905,0x1],
[0x76c02af121c6f727bcc3738de42a4bac0,0x1db0283483ba61,0x38225979cd,0x209b8b1,0x1]] (by decide +kernel)
def b23 : Book := ⟨plan23,x88021_64474,4818,1653988432,1,11000,1026,667,0,6000000000,168518644537096746186630386941116,443663901883923216,827235669895749089587855936⟩
theorem c23 : b23.Checked := ⟨valid88021_64474,audit23.audit,by decide +kernel,tail88021,by decide +kernel⟩

def plan24 : Page := ⟨24,88021,28892,728000,1,8,28079674,1208,46967,3078,177,19,459,2064,3668⟩
theorem audit24 : plan24.Stamped 0 3668 836804619352194038483092992 :=
  Page.Stamped.gather [[0xedb4b2494eaf4924512c17b1f,0x3b620bf85de2678f9e4fb978ececf95b4b4baf5,0xed82037bd2d7cdaf3ebea61ea43ac5,0x1c49252690ba84,0x14432767a28,0x4144ef99a,0x209b8a0],
[0x76da5aec315ce074cb2914bf7b17,0x3b6c022f0ebc56f213ca7786ef9ebf1c4b1baeb,0xed812482726339d4e84ba4ae9f7ab8,0x38925188bba72,0x124946f3a0e,0x9042f970,0x84a],
[0x76d80afb252e5cd576d948a4bd3b0f,0xedb1023b8c0e46795ee6639cdf640ae3ae1,0xed884116de6bb869bbaaa,0x3892196863a5f,0x24246739f1,0x9035793f,0x1],
[0x3b6d8157125dd2b1cc9f6d32ca4babb06,0x3b6c4876e2a38dce4af96fe6ab9e8f6a7feaa7ad6,0x7624848a6977a9c,0x704124803a4a,0x28145e39d1,0x1025f907,0x1],
[0x3b6c053840e2cf8fae4f3c9134922b7fafd,0xedb10b9c8c4e3e79305ce47409e26bea67acb,0x76c0848a692fa8c,0x924a479fa34,0x5025439ae,0x213b8c5,0x1],
[0x76d814f0adc627223ca77b1b4994b53af3,0xed806f200e0e45f951e6879e5e883a56ea1fabe,0xec4925268e3a7b,0xe04a472fa1b,0x43076493985,0x876,0x1],
[0x76d803fe1b78d4e483d323db85a0b1fae9,0x3b6c0018dc7f7271cbcf383da3de9d7ab1,0xed89251688fa69,0x140a26b3a00,0x823c7958,0x817,0x1],
[0x76c0a3856e21b8e5e4bf96ceeb4d297eaebadf,0xec0072e07272534997aa3,0x3b044a4833a55,0x249462b9e1,0x102df924,0x1]] (by decide +kernel)
def b24 : Book := ⟨plan24,x88021_64474,4818,1653988432,1,11000,1026,667,0,6000000000,161895910169336076484295866719846,443663901883923216,836804619352194038483092992⟩
theorem c24 : b24.Checked := ⟨valid88021_64474,audit24.audit,by decide +kernel,tail88021,by decide +kernel⟩

def plan25 : Page := ⟨25,88021,28892,710000,1,8,28079674,1208,46967,3078,185,19,441,2064,3521⟩
theorem audit25 : plan25.Stamped 0 3521 819437158537204499689649280 :=
  Page.Stamped.gather [[0x3b6d033775c70fe7457d14514c17b1d,0x76d81270a5c667231caafa8f1fadc2b47af3,0x76c488fe33791fe5db9bdf517f6a3bab9,0x1c1041948aba6d,0x140966f7a0b,0x9045b976,0x86c],
[0x76db4b2aa8f4f437ca4520bf3b16,0x76d803ae1a78dbe49b963ece3f95c4b17ae8,0x1db222cf9289ccb73b5d0afa9f3aa9,0x38208a485ba5b,0x120a267f9f1,0xa039b94a,0x815],
[0xedb01df2bae1d6eda4514bd3b0e,0xedb10a5c4171d7c9afa69f9d8f236ae3add,0x3b6248d9e0b3f36bcfbfa99fa98,0x704122803a48,0x21045ff9d4,0x102c3919,0x1],
[0x1db6d6c921c1f0a64b2babb05,0xed800d5c4e71f7ca2f303cdc73e5e48aabad0,0x76c41201ca1f315ceaf293fa88,0x7028247a7a33,0x49256f9b4,0x101cb8e1,0x1],
[0xedb00ff6585c39aaeda4594b83afc,0x1db60442716fc8672abcc9f3a9ec8a6bac3,0x76c4224b48dfa78,0xe212273fa1c,0x4144d3990,0x20ab89f,0x1],
[0x76db024e22bc8557992ed36522b57af3,0xed8837e44ff04b3f363edaa27ab4,0x76c0f3a2516893a67,0x108166d3a03,0x94423968,0x852,0x1],
[0xedb00ee0ebda4e7978f1b68b2b27ae8,0x3b6c00175c78f263cc4739fd06789d7aa4,0x76c830f451483fa55,0x1c8226579e8,0x9235b93b,0x1,0x1],
[0x1db023e1478cae45f954f2a8916af7add,0x76c00a0e363912e55b9a8e7b7a29e983a92,0x3b108a47e7a41,0x24145d39ca,0x10277908,0x1]] (by decide +kernel)
def b25 : Book := ⟨plan25,x88021_64474,4818,1653988432,1,11000,1026,667,0,6000000000,151915448573035552955882991583494,443663901883923216,819437158537204499689649280⟩
theorem c25 : b25.Checked := ⟨valid88021_64474,audit25.audit,by decide +kernel,tail88021,by decide +kernel⟩

def HighOne (g : Decoders) (s : K) (U₀ : Finset K) : Prop :=
  ∀ {Γ : Finset K} {P : Ideal R} {F : R} {H : Raw} {d : ℕ},
    Γ ⊆ U₀ → On g s P Γ → PlaneLaw P F d → InGraph P F H → TwoLight P →
    17 ≤ planeX F → planeX F ≤ 25 → planeY F = 1 → 0 < planeA F → planeA F ≤ 11000 →
    0 < planeB F → planeB F ≤ 8 → Γ.card < 60000000000000000

theorem highOne (hl : 1026 ≤ h) (hu : h ≤ 1208) (hm : 667 ≤ m) (hm' : m ≤ h)
    (hp : PointPrice (pair g s) U₀ μ) (hμ : 0 ≤ μ) (hw : μ ≤ rate p7000 h)
    (ch : Chord r g U₀ B₀ V f a s) (agree : ∀ z ∈ U₀, 178305 ≤ (marks r (g z)).card)
    (he : (a+1004 ≤ B₀.natDegree ∧ 1004 ≤ B₀.natDegree+a) ∧ h ≤ B₀.natDegree+a ∧ B₀.natDegree ≤ a+h)
    (lif : ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47275+h ≤ τ+2*m → HasMixedLift g s U₀ h τ C) :
    HighOne g s U₀ := by
  intro Γ P F H d sub hon l graph light hx hx' hy ha ha' hb hb'
  have pick : ∃ b : Book, b.Checked ∧ b.p.x = planeX F ∧ b.al = 1 ∧ b.ah = 11000 ∧
      b.p.lo = 1 ∧ b.p.hi = 8 ∧ b.lo = 1026 ∧ b.simple = 667 ∧ b.save = 0 ∧ b.p.top = 1208 ∧
      b.fee = 6000000000 := by
    interval_cases planeX F
    · exact ⟨b17,c17,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact ⟨b18,c18,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact ⟨b19,c19,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact ⟨b20,c20,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact ⟨b21,c21,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact ⟨b22,c22,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact ⟨b23,c23,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact ⟨b24,c24,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact ⟨b25,c25,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨b,ok,hX,al,ah,bl,bh,lo,sm,sv,top,fee⟩ := pick
  have w : b.Window (planeA F) (planeB F) h m :=
    ⟨by omega,hl,by omega,by omega,hm',by omega⟩
  have hcap : μ ≤ rate p7000 1208 := by
    refine hw.trans ?_
    unfold rate
    have ht := quoteMono71 hu
    gcongr
  have hr : μ*150 ≤ 1/10 := by
    refine (mul_le_mul_of_nonneg_right hcap (by norm_num)).trans ?_
    norm_num [rate,p7000,quoteHeight71]
  have shift : HasMixedLift g s U₀ h (Book.tangent h m) (b.breadth h) := by
    unfold Book.breadth Book.tangent
    apply lif <;> omega
  have hlt := Book.label_bound ok w hX.symm hx' hy ha ha' hb hon (restrict_price hp sub)
    hμ hr sub ch agree he shift l graph light (by rwa [top])
  rw [fee] at hlt
  exact hlt
end Sextic.High
end Iris71.Geo.Radial
end
