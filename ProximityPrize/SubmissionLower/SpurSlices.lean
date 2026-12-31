import ProximityPrize.SubmissionLower.Iris7112
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 19000
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71 Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω

/-- Only retain spurPivot blocks through twice the current jet depth plus a fixed allowance.
This bounds the extra degree needed to clear a projected jet. -/
def spurPivotCap (q : Tray) (i j : ℕ) := min (limit q i) (2*(j-1)+2)
def spurPivotSize (q : Tray) (i j : ℕ) := min (q.room i) (q.depth i + spurPivotCap q i j)
structure spurWideRow (q : Tray) (i τ t c n p M : ℕ) (μ : ℚ) where
  k : ℕ
  m : ℕ → ℕ
  u : ℕ → ℚ
  s : ℕ → ℚ
  hd : k ≤ q.depth i
  hw : 2*k ≤ q.room i
  hx : ∀ j ≤ k, (j.factorial : Ω) ≠ 0
  ht : ∀ j ≤ k, t*i+c*j+τ*(m j-1) < n
  ha : ∀ j ≤ k, q.sizes i (spurPivotCap q i (k+1)) j 1 < p
  hm : ∀ j ≤ k, 0 < m j
  hu : ∀ j ≤ k, 0 ≤ u j
  hl : ∀ j ≤ k, u j < 1
  hs : ∀ j ≤ k, μ*((1-(s j)^2)*(q.sizes i (spurPivotCap q i (k+1)) j 0)) ≤ u j*m j
  cut : ∀ j ≤ k, let r := q.sizes i (spurPivotCap q i (k+1)) j;
    JetVolume7111.Enhanced (r 0) ↑(r 1+p*r 2) (m j) (s j) (cost (u j)) M (u j)

variable {F : R} {H : Flow.Raw} {G : Root F} [Fact (Irreducible (plane F))]
variable {L T den num : V₃} {d A B i τ t c n p M d₀ w₀ k : ℕ}
variable {μ : ℚ} {q : Tray} {U : System} {P : Ideal R}
variable {Δ : Finset K} {Z₅ : K → Fin 5 → Ω} {Y₂ : K → Fin 2 → Ω}

def spurWideRow.pay (r : spurWideRow q i τ t c n p M μ) :=
  wideCharge (q.depth i) (q.room i) (q.left i) (q.right i) q.a q.b (spurPivotCap q i (r.k+1)) r.k p r.s


end Iris71.Geo.Radial.Quintic
end
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71 Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω
structure spurWidePricing (q : Tray) (i τ t c cut p M R₀ : ℕ) (μ : ℚ) (B : ℕ → ℕ → ℚ) : Prop where
  nonneg : ∀ j ≤ limit q i, ∀ m < R₀, 0 ≤ B j m
  rows : ∀ n, start i τ t cut ≤ n → ∃ r : spurWideRow q i τ t c (n+1) p M μ,
    r.k = min (limit q i) ((n-start i τ t cut)/c) ∧ r.pay ≤ residual q i τ t c cut R₀ n B


end Iris71.Geo.Radial.Quintic
end
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71 Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω
def spurDiscount (q : Tray) (i j : ℕ) : ℕ :=
  ∑ k ∈ range (spurPivotCap q i j+1), cutWeight q i j k

def spurSaving (q : Tray) (I₀ : ℕ) : ℕ :=
  ∑ i ∈ range I₀, ∑ j ∈ range (limit q 0), spurDiscount q i (j+1)

variable {q : Tray} {i j k m A B : ℕ} {L T den num : V₃}

theorem spurBlock_exists (hp : Pivots L T den) (q : Tray) (i j k : ℕ) (hj : 0 < j) (hk : k ≤ spurPivotCap q i j) :
    ∃ V : System, V ≤ fringe q i (k+1) ∧ cutWeight q i j k ≤ finrank Ω V ∧
      (∀ v ∈ V, den^j ∣ (project L T (spurPivotSize q i j) v).coeff k → v = 0) := by
  by_cases h : j ≤ k ∧ q.room i - 2*k + 4 ≤ q.depth i - k
  · obtain ⟨I,hI,hf⟩ := hp (j:=j) h.2
    let Φ := block I k (q.A-q.a*i) (q.B-q.b*i)
    have hsize : spurPivotSize q i j = q.room i := by unfold spurPivotSize; omega
    have elim : ∀ f, den^j ∣ (project L T (spurPivotSize q i j) (Φ f)).coeff k → f = 0 := by
      intro f hdiv
      rw [hsize,show Φ f = block I k _ _ f from rfl,block_coeff] at hdiv
      funext z a b
      exact hf _ _ f hdiv z a b
    have hinj : Function.Injective Φ := by
      apply (injective_iff_map_eq_zero Φ).mpr
      intro f he
      exact elim f (by rw [he,map_zero,Polynomial.coeff_zero];exact dvd_zero _)
    refine ⟨LinearMap.range Φ,?_,?_,?_⟩
    · rintro _ ⟨f,rfl⟩
      apply block_mem
      intro z
      have := hI z
      unfold spurPivotCap limit Tray.depth Tray.room at *
      omega
    · rw [cutWeight,if_pos h,LinearMap.finrank_range_of_inj hinj]
      rw [Module.finrank_pi_fintype,Module.finrank_pi_fintype,Module.finrank_pi]
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
      exact le_of_eq (by ring)
    · rintro _ ⟨f,rfl⟩ hd
      rw [elim f hd,map_zero]
  refine ⟨⊥,bot_le,by simp [cutWeight,h],?_⟩
  intro v hv _
  simpa only [Submodule.mem_bot] using hv

lemma spurSelected_space_partial (hp : Pivots L T den) (hn : den ≠ 0)
    (num : V₃) (q : Tray) (i j : ℕ) (hj : 0 < j)
    (N : ℕ) (hN : N ≤ spurPivotCap q i j+1) :
    ∃ E : System, E ≤ fringe q i (max j N) ∧ fringe q i j ≤ E ∧
      finrank Ω (fringe q i j) + ∑ k ∈ range N, cutWeight q i j k ≤ finrank Ω E ∧
      (∀ v ∈ E, divisorLine den num ^ j ∣ project L T (spurPivotSize q i j) v → v ∈ fringe q i j) := by
  induction N with
  | zero =>
    refine ⟨fringe q i j, fringe_mono q i (le_max_left ..), le_rfl, ?_, fun v hv _ => hv⟩
    simp
  | succ k ih =>
    obtain ⟨E,hE,hsmall,hsize,hh⟩ := ih (by omega)
    rw [sum_range_succ]
    by_cases h : k < j
    · refine ⟨E, hE.trans (fringe_mono q i (by omega)), hsmall, ?_, hh⟩
      simpa [cutWeight,not_le.mpr h] using hsize
    have hlow : E ≤ fringe q i k := by rwa [max_eq_right (by omega : j ≤ k)] at hE
    obtain ⟨V,hV,hgain,helim⟩ := spurBlock_exists hp q i j k hj (by omega)
    have hEV : E ⊔ V ≤ fringe q i (k+1) :=
      sup_le (hlow.trans (fringe_mono q i (Nat.le_succ k))) hV
    have finE := Submodule.finiteDimensional_of_le hlow
    have finV := Submodule.finiteDimensional_of_le hV
    have hd : E ⊓ V = ⊥ := by
      apply le_bot_iff.mp
      intro v hv
      rw [Submodule.mem_bot]
      exact helim v hv.2 (by rw [project_below (hlow hv.1)];exact dvd_zero _)
    refine ⟨E ⊔ V,hEV.trans (fringe_mono q i (le_max_right ..)),hsmall.trans le_sup_left,?_,?_⟩
    · have hr := Submodule.finrank_sup_add_finrank_inf_eq E V
      rw [hd,finrank_bot,add_zero] at hr
      omega
    intro v hv hdiv
    have hdeg : degreeOf 2 v ≤ k := (fringe_size (hEV hv)).2
    have ht := top_divisible hn ((project_degree ..).trans hdeg) hdiv
    obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp hv
    rw [map_add,Polynomial.coeff_add,project_below (hlow hu),zero_add] at ht
    have hz := helim w hw ht
    rw [hz,add_zero] at hdiv ⊢
    exact hh u hu hdiv

lemma spurSelected_space (hp : Pivots L T den) (hn : den ≠ 0)
    (num : V₃) (q : Tray) (i j : ℕ) (hj : 0 < j) :
    ∃ E : System, E ≤ fringe q i (spurPivotCap q i j+1) ∧ fringe q i j ≤ E ∧
      finrank Ω (fringe q i j) + spurDiscount q i j ≤ finrank Ω E ∧
      (∀ v ∈ E, divisorLine den num ^ j ∣ project L T (spurPivotSize q i j) v → v ∈ fringe q i j) := by
  obtain ⟨E,hE,hsmall,hsize,hh⟩ := spurSelected_space_partial hp hn num q i j hj (spurPivotCap q i j+1) le_rfl
  refine ⟨E,?_,hsmall,hsize,hh⟩
  by_cases ht : j ≤ spurPivotCap q i j+1
  · exact hE.trans (fringe_mono q i (by omega))
  have he : spurPivotCap q i j=limit q i := by unfold spurPivotCap at *;omega
  rw [he]
  exact fun _ hv => full_space _ (hE hv).1


end Iris71.Geo.Radial.Quintic
end
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71 Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω
variable {F : R} {H : Flow.Raw} {G : Root F} [Fact (Irreducible (plane F))]
variable {P : Ideal R} {L T den num : V₃} {A B d₀ w₀ d : ℕ} {U : System}

def spurNetStrip (q : Tray) (i j : ℕ) : ℚ := strip q i j - spurDiscount q i j

theorem Data.spurProject_ann (g : Data F H G (planeA F) (planeB F) L T den num)
    (law : Law F (jetH H) (topH H) (botH H) G)
    {q : Tray} {i j : ℕ} {v : R} (hv : v ∈ fringe q i (spurPivotCap q i j+1)) (hf : F ∣ v) :
    project L T (spurPivotSize q i j) v = 0 := by
  have hq := fringe_size hv
  have eq := project_eq (j:=0) (δ:=spurPivotCap q i j) hq.1 (by simpa using hq.2) g.lead g.root
  have hz : vertical F v = 0 := by
    obtain ⟨u,rfl⟩ := hf
    have hzero : residue F F = 0 := AdjoinRoot.mk_eq_zero.mpr (dvd_refl _)
    rw [map_mul,vertical_free _ law.free,hzero,map_zero,zero_mul]
  rw [hz, Polynomial.zero_comp, mul_zero] at eq
  simp only [clearing,Nat.add_zero] at eq
  exact (Polynomial.map_eq_zero_iff (IsFractionRing.injective V₃ Scalar)).mp
    ((Polynomial.map_eq_zero_iff (AdjoinRoot.of (plane F)).injective).mp eq)

theorem Data.spurRoom (g : Data F H G (planeA F) (planeB F) L T den num)
    (law : Law F (jetH H) (topH H) (botH H) G) (l : PlaneLaw P F d)
    (hp : Pivots L T den) (A B d₀ w₀ i j : ℕ) (hj : 0 < j) :
    let q := tray F A B d₀ w₀
    let V := times (MvPolynomial.X 2 ^ j) (bin q (i+1) j)
    ∃ E : System, E ≤ fringe q i (spurPivotCap q i j+1) ∧
      (∀ v ∈ E, divisorLine den num ^ j ∣ project L T (spurPivotSize q i j) v → v ∈ fringe q i j) ∧
      E ⊓ times F V = ⊥ ∧ E ⊔ times F V ≤ bin q i 0 ∧
      (finrank Ω (bin q i 0):ℚ) ≤ finrank Ω ↥(E ⊔ times F V) + spurNetStrip q i j := by
  let q := tray F A B d₀ w₀
  let V := times (MvPolynomial.X 2 ^ j) (bin q (i+1) j)
  obtain ⟨E,hE,_,hsize,hh⟩ := spurSelected_space hp g.live num q i j hj
  have finE := Submodule.finiteDimensional_of_le hE
  have h₀ : times F V ≤ times (MvPolynomial.X 2 ^ j) (bin q i j) := by
    rintro _ ⟨_,⟨Q,hQ,rfl⟩,rfl⟩
    exact ⟨F*Q,(mul_bin l).mpr hQ,mul_left_comm ..⟩
  have h₁ : E ⊔ times F V ≤ bin q i 0 :=
    sup_le (hE.trans inf_le_left) (h₀.trans (le_sup_right.trans_eq (split_jet q i j)))
  have h₇ : E ⊓ times F V = ⊥ := by
    apply le_bot_iff.mp
    intro v hv
    have hF : F ∣ v := by
      obtain ⟨w,_,hw⟩ := hv.2
      exact ⟨w,hw.symm⟩
    have hlow := hh v hv.1 (by rw [g.spurProject_ann law (hE hv.1) hF];exact dvd_zero _)
    exact (le_of_eq (cut_disjoint q i j (bin q i j))) (show v ∈ _ from ⟨hlow,h₀ hv.2⟩)
  refine ⟨E,hE,hh,h₇,h₁,?_⟩
  have h₅ := Submodule.finrank_sup_add_finrank_inf_eq E (times F V)
  have h₆ := Submodule.finrank_sup_add_finrank_inf_eq (fringe q i j)
    (times (MvPolynomial.X 2 ^ j) (bin q i j))
  have hw : (MvPolynomial.X 2 : R)^j ≠ 0 := pow_ne_zero _ (X_ne_zero _)
  rw [h₇,finrank_bot,add_zero,rank_times law.prime.ne_zero] at h₅
  rw [cut_disjoint,finrank_bot,add_zero,split_jet,rank_times hw] at h₆
  have h₈ : finrank Ω V = finrank Ω (bin q (i+1) j) := rank_times hw _
  have hdim : finrank Ω (bin q i 0) + finrank Ω (bin q (i+1) j) + spurDiscount q i j ≤
      finrank Ω ↥(E ⊔ times F V) + finrank Ω (bin q i j) := by omega
  have hr := Nat.cast_le (α:=ℚ) |>.mpr hdim
  simp only [Nat.cast_add] at hr
  change (finrank Ω (bin q i 0):ℚ) ≤ finrank Ω ↥(E ⊔ times F V) + spurNetStrip q i j
  unfold spurNetStrip strip
  linarith only [hr]

theorem Data.spurNet_nonneg (g : Data F H G (planeA F) (planeB F) L T den num)
    (law : Law F (jetH H) (topH H) (botH H) G) (l : PlaneLaw P F d)
    (hp : Pivots L T den) (A B d₀ w₀ i k : ℕ) :
    0 ≤ spurNetStrip (tray F A B d₀ w₀) i (k+1) := by
  obtain ⟨E,_,_,_,h₁,hr⟩ := g.spurRoom law l hp A B d₀ w₀ i (k+1) (by omega)
  have hf := Submodule.finiteDimensional_of_le h₁
  have h₂ := Nat.cast_le (α:=ℚ) |>.mpr (Submodule.finrank_mono h₁)
  exact nonneg_of_le_add_right (h₂.trans hr)

theorem Data.spurWide_bound (g : Data F H G (planeA F) (planeB F) L T den num)
    (law : Law F (jetH H) (topH H) (botH H) G) (l : PlaneLaw P F d)
    (hp : Pivots L T den)
    (hu : U ≤ bin (tray F A B d₀ w₀) 0 0) (i k : ℕ) (M : ℚ)
    (hcost : ∀ (S : System) [Module.Finite Ω S], S ≤ successive U F i →
      ∀ Q : S →ₗ[Ω] R, (∀ v, Q v ∈ fringe (tray F A B d₀ w₀) i (spurPivotCap (tray F A B d₀ w₀) i (k+1)+1)) →
      (∀ v : S, vertical F (v:R) = vertical F (Q v)) →
      (∀ v : S, (∀ j < k+1, JetVolume7111.Graph.jet den num j
          (project L T (spurPivotSize (tray F A B d₀ w₀) i (k+1)) (Q v)) = 0) →
        project L T (spurPivotSize (tray F A B d₀ w₀) i (k+1)) (Q v) = 0) →
      (finrank Ω S:ℚ) ≤ finrank Ω (successive U F (i+1)) + M) :
    (finrank Ω (successive U F i):ℚ) - finrank Ω (successive U F (i+1)) ≤
      spurNetStrip (tray F A B d₀ w₀) i (k+1) + M := by
  let q := tray F A B d₀ w₀
  let V := times (MvPolynomial.X 2 ^ (k+1)) (bin q (i+1) (k+1))
  obtain ⟨E,hE,hred,hd,hsub,hr⟩ := g.spurRoom law l hp A B d₀ w₀ i (k+1) (by omega)
  let S := (E ⊔ times F V) ⊓ successive U F i
  have hi := success_le l hu i
  have hu₀ := Submodule.finiteDimensional_of_le hi
  have hu₁ := Submodule.finiteDimensional_of_le (success_le l hu (i+1))
  have finE := Submodule.finiteDimensional_of_le hE
  have h₁ : (E ⊔ times F V) ⊔ successive U F i ≤ bin q i 0 := sup_le hsub hi
  have h₂ := Submodule.finrank_mono h₁
  have h₄ := Submodule.finrank_sup_add_finrank_inf_eq (E ⊔ times F V) (successive U F i)
  obtain ⟨Q,hQ⟩ := take_left _ _ S hd inf_le_left
  have h₃ := hcost S inf_le_right Q (fun v => hE (hQ v).1)
    (fun v => vertical_sub law (hQ v).2) (by
      intro v hz
      have hdiv := JetVolume7111.Graph.factor (P:=project L T (spurPivotSize q i (k+1)) (Q v))
        (j:=k+1) g.live g.cop hz
      have hsmall := hred _ (hQ v).1 hdiv
      exact JetVolume7111.Graph.finish_partial_jet
        ((project_degree ..).trans (fringe_size hsmall).2) hz)
  have hdim : finrank Ω ↥(E ⊔ times F V) + finrank Ω (successive U F i) ≤
      finrank Ω (bin q i 0) + finrank Ω S := by
    dsimp only [S]
    omega
  have hc := Nat.cast_le (α:=ℚ) |>.mpr hdim
  simp only [Nat.cast_add] at hc
  change (finrank Ω (bin q i 0):ℚ) ≤ finrank Ω ↥(E ⊔ times F V) + spurNetStrip q i (k+1) at hr
  change (finrank Ω (successive U F i):ℚ) - finrank Ω (successive U F (i+1)) ≤
      spurNetStrip q i (k+1) + M
  linarith only [hr,hc,h₃]


end Iris71.Geo.Radial.Quintic
end
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71 Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω
variable {F : R} {H : Flow.Raw} {G : Root F} [Fact (Irreducible (plane F))]
variable {L T den num : V₃} {d A B i τ t c n p M d₀ w₀ k : ℕ}
variable {μ : ℚ} {q : Tray} {U : System} {P : Ideal R}
variable {Δ : Finset K} {Z₅ : K → Fin 5 → Ω} {Y₂ : K → Fin 2 → Ω}

theorem Data.spurWide_step (g : Data F H G (planeA F) (planeB F) L T den num)
    (law : Law F (jetH H) (topH H) (botH H) G) (l : PlaneLaw P F d)
    (hp : Pivots L T den) (reg : ∀ z ∈ Δ, Regular F (jetH H) (botH H) (Z₅ z))
    (tag : ∀ z ∈ Δ, aeval (Z₅ z) (pderiv 3 F) ≠ 0)
    (ht : t ≤ c) (hc : c ≤ τ) (he : ∀ z ∈ Δ, Z₅ z 4 = Z₅ z 3^p)
    (hy : ∀ z ∈ Δ, Y₂ z = ![Z₅ z 3,Z₅ z 0]) (hi : Set.InjOn Y₂ (Δ:Set K))
    (hprice : PointPrice Y₂ Δ μ) (hμ : 0 ≤ μ)
    (hU : U ≤ bin (tray F A B d₀ w₀) 0 0)
    (hon : ∀ v ∈ U, ∀ z ∈ Δ, WOrd (jetWeights τ t c) (Z₅ z) v n)
    (r : spurWideRow (tray F A B d₀ w₀) i τ t c n p Δ.card μ) :
    (finrank Ω (successive U F i):ℚ) - finrank Ω (successive U F (i+1)) ≤
      spurNetStrip (tray F A B d₀ w₀) i (r.k+1) + r.pay := by
  have hfin := Submodule.finiteDimensional_of_le (success_le l hU (i+1))
  refine g.spurWide_bound law l hp hU i r.k r.pay ?_
  intro S inst hs Q hq hv hdone
  have hd := fun v => (fringe_size (hq v)).1
  have hk := fun v => (fringe_size (hq v)).2
  let q := tray F A B d₀ w₀
  have hlim : r.k ≤ limit q i := le_min r.hd (by have := r.hw; change 2*r.k ≤ q.room i at this;omega)
  have hcap : 2*spurPivotCap q i (r.k+1) ≤ q.room i := by unfold spurPivotCap limit; omega
  have hmax : spurPivotCap q i (r.k+1) ≤ q.depth i := by unfold spurPivotCap limit; omega
  have hwithin : r.k ≤ spurPivotCap q i (r.k+1) := by unfold spurPivotCap; omega
  have hproj := g.slice_prefix law reg tag ht hc r.ht hwithin hmax hcap r.hx Q hd hk
    (fun v => ⟨(v:R),hv v,hon _ (hs v.property)⟩) r.ha he hy hi hprice hμ r.hm r.hu r.hl r.hs hdone r.cut
  have hker := Nat.cast_le (α:=ℚ) |>.mpr (g.kernel_bound law S hs Q hd hk hv)
  rw [Nat.cast_add] at hker
  exact hker.trans (add_le_add (le_refl _) hproj)


end Iris71.Geo.Radial.Quintic
end
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71 Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω
def spurNetUpfront (q : Tray) (i a c n : ℕ) :=
  pulse 0 a n 0 (strip q i 0) + course a c (limit q i) n (fun j => spurNetStrip q i (j+1))

lemma spurNet_early {q : Tray} {i a c n : ℕ} (hpos : ∀ j, 0 ≤ spurNetStrip q i (j+1)) (h : n < a) :
    strip q i 0 ≤ spurNetUpfront q i a c n := by
  unfold spurNetUpfront
  have h₁ := course_nn (N:=limit q i) (x:=fun j => spurNetStrip q i (j+1))
    (fun j _ => hpos j) a c n
  exact le_add_of_le_of_nonneg (by simp [pulse,h]) h₁

lemma spurNet_late {q : Tray} {i a c n : ℕ} (hpos : ∀ j, 0 ≤ spurNetStrip q i (j+1)) (hc : 0 < c) (h : a ≤ n) :
    spurNetStrip q i (min (limit q i) ((n-a)/c)+1) ≤ spurNetUpfront q i a c n := by
  unfold spurNetUpfront
  refine le_add_of_nonneg_of_le (pulse_nn (strip_nn ..) ..) ?_
  by_cases h₀ : limit q i ≤ (n-a)/c
  · rw [min_eq_left h₀,spurNetStrip,strip_end q i _ le_rfl]
    refine le_trans (sub_le_self _ (Nat.cast_nonneg _)) ?_
    exact course_nn (fun j _ => hpos j) _ _ _
  rw [min_eq_right (le_of_not_ge h₀)]
  refine course_le (fun j _ => hpos j) (lt_of_not_ge h₀) ?_ ?_
  · have := Nat.mul_div_le (n-a) c
    omega
  have ha := Nat.mod_add_div (n-a) c
  have hb := Nat.mod_lt (n-a) hc
  rw [Nat.mul_succ]
  omega


end Iris71.Geo.Radial.Quintic
end
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71 Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω
variable {F : R} {H : Flow.Raw} {G : Root F} [Fact (Irreducible (plane F))]
variable {L T den num : V₃} {d A B i τ t c n p M d₀ w₀ k cut R₀ I₀ : ℕ}
variable {μ : ℚ} {q : Tray} {U : System} {P : Ideal R}
variable {Δ : Finset K} {Z₅ : K → Fin 5 → Ω} {Y₂ : K → Fin 2 → Ω}

def spurNetAmount (q : Tray) (i τ t c cut R₀ n : ℕ) (B : ℕ → ℕ → ℚ) :=
  spurNetUpfront q i (start i τ t cut) c n + residual q i τ t c cut R₀ n B

theorem Data.spurWide_level (g : Data F H G (planeA F) (planeB F) L T den num)
    (law : Law F (jetH H) (topH H) (botH H) G) (l : PlaneLaw P F d)
    (hp : Pivots L T den) (reg : ∀ z ∈ Δ, Regular F (jetH H) (botH H) (Z₅ z))
    (tag : ∀ z ∈ Δ, aeval (Z₅ z) (pderiv 3 F) ≠ 0)
    (hc₀ : 0 < c) (ht : t ≤ c) (hc : c ≤ τ) (he : ∀ z ∈ Δ, Z₅ z 4 = Z₅ z 3^p)
    (hy : ∀ z ∈ Δ, Y₂ z = ![Z₅ z 3,Z₅ z 0]) (hi : Set.InjOn Y₂ (Δ:Set K))
    (hprice : PointPrice Y₂ Δ μ) (hμ : 0 ≤ μ)
    (hU : U ≤ bin (tray F A B d₀ w₀) 0 0)
    (hon : ∀ v ∈ U, ∀ z ∈ Δ, WOrd (jetWeights τ t c) (Z₅ z) v (n+1))
    (hend : bin (tray F A B d₀ w₀) I₀ 0 = ⊥)
    (b : ℕ → ℕ → ℕ → ℚ)
    (hpay : ∀ i < I₀, spurWidePricing (tray F A B d₀ w₀) i τ t c cut p Δ.card R₀ μ (b i)) :
    (finrank Ω U:ℚ) ≤ ∑ i ∈ range I₀, spurNetAmount (tray F A B d₀ w₀) i τ t c cut R₀ n (b i) := by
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
  unfold spurNetAmount
  by_cases h : n < start i τ t cut
  · refine (empty_step law l hU i).trans (le_add_of_le_of_nonneg (spurNet_early (g.spurNet_nonneg law l hp A B d₀ w₀ i) h) ?_)
    exact sum_nonneg fun j hj =>
      course_nn (pr.nonneg j (Nat.le_of_lt_succ (mem_range.mp hj))) _ _ _
  obtain ⟨r,hk',hr⟩ := pr.rows n (le_of_not_gt h)
  refine (g.spurWide_step law l hp reg tag ht hc he hy hi hprice hμ hU hon r).trans (add_le_add ?_ hr)
  rw [hk']
  exact spurNet_late (g.spurNet_nonneg law l hp A B d₀ w₀ i) hc₀ (le_of_not_gt h)


end Iris71.Geo.Radial.Quintic
end
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71 Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω
lemma spurNet_amount_sum {q : Tray} {i τ t c cut p M R₀ : ℕ} {μ : ℚ} {b : ℕ → ℕ → ℚ}
    (hpos : ∀ j, 0 ≤ spurNetStrip q i (j+1))
    (pr : spurWidePricing q i τ t c cut p M R₀ μ b) (H₀ : ℕ) :
    (∑ n ∈ range H₀, spurNetAmount q i τ t c cut R₀ n b) ≤
      (start i τ t cut:ℚ) * strip q i 0 +
      c * (∑ j ∈ range (limit q 0), spurNetStrip q i (j+1)) + τ * volume q i R₀ b := by
  have hlim : limit q i ≤ limit q 0 := by unfold limit Tray.depth Tray.room; omega
  unfold spurNetAmount spurNetUpfront residual volume
  rw [sum_add_distrib,sum_add_distrib]
  refine add_le_add (add_le_add (pulse_sum (strip_nn ..) ..) ?_) ?_
  · refine (course_sum (x:=fun j => spurNetStrip q i (j+1)) (N:=limit q i)
      (fun j _ => hpos j) _ _ _).trans ?_
    exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (range_mono hlim) (fun j _ _ => hpos j)) (Nat.cast_nonneg _)
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun j hj =>
    course_sum (pr.nonneg j (Nat.le_of_lt_succ (mem_range.mp hj))) _ _ _


end Iris71.Geo.Radial.Quintic
end
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71 Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω
lemma spurNet_charges_sum {q : Tray} {τ t c cut p M I₀ R₀ : ℕ} {μ : ℚ} {b : ℕ → ℕ → ℕ → ℚ}
    (hpos : ∀ i j, 0 ≤ spurNetStrip q i (j+1))
    (pr : ∀ i < I₀, spurWidePricing q i τ t c cut p M R₀ μ (b i)) (H₀ : ℕ) :
    (∑ n ∈ range H₀, ∑ i ∈ range I₀, spurNetAmount q i τ t c cut R₀ n (b i)) ≤
      bill q τ t c cut I₀ R₀ b - (c:ℚ) * spurSaving q I₀ := by
  rw [sum_comm]
  refine (sum_le_sum (fun i hi => spurNet_amount_sum (hpos i) (pr i (mem_range.mp hi)) H₀)).trans ?_
  unfold bill start spurSaving
  simp only [spurNetStrip,Nat.cast_add,Nat.cast_mul,Nat.cast_sum,add_mul,sum_sub_distrib,
    sum_add_distrib,mul_assoc,←mul_sum]
  rw [mul_sub, ← add_sub_assoc, sub_add_eq_add_sub]
  apply sub_le_sub_right
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) le_rfl
  · exact mul_le_mul_of_nonneg_left (weighted_tail ..) (Nat.cast_nonneg _)
  · exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (tail_sum ..) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  rw [sum_comm]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => tail_sum ..) (Nat.cast_nonneg _)

theorem spurTotal_pivots {F : R} {H : Flow.Raw} {G : Root F} [Fact (Irreducible (plane F))]
    {d A B τ t c p d₀ w₀ cut R₀ I₀ : ℕ} {μ : ℚ} {P : Ideal R}
    {Δ : Finset K} {Z₅ : K → Fin 5 → Ω} {Y₂ : K → Fin 2 → Ω}
    (law : Law F (jetH H) (topH H) (botH H) G) (l : PlaneLaw P F d) {L T den num : V₃}
    (g : Data F H G (planeA F) (planeB F) L T den num) (hp : Pivots L T den)
    
    (reg : ∀ z ∈ Δ, Regular F (jetH H) (botH H) (Z₅ z))
    (tag : ∀ z ∈ Δ, aeval (Z₅ z) (pderiv 3 F) ≠ 0)
    (hc₀ : 0 < c) (ht : t ≤ c) (hc : c ≤ τ) (he : ∀ z ∈ Δ, Z₅ z 4 = Z₅ z 3^p)
    (hY : ∀ z ∈ Δ, Y₂ z = ![Z₅ z 3,Z₅ z 0]) (hi : Set.InjOn Y₂ (Δ:Set K))
    (hprice : PointPrice Y₂ Δ μ) (hμ : 0 ≤ μ)
    (U : ℕ → System) (hU : ∀ n, U n ≤ bin (tray F A B d₀ w₀) 0 0)
    (hon : ∀ n, ∀ v ∈ U n, ∀ z ∈ Δ, WOrd (jetWeights τ t c) (Z₅ z) v (n+1))
    (hend : bin (tray F A B d₀ w₀) I₀ 0 = ⊥)
    (b : ℕ → ℕ → ℕ → ℚ)
    (hpay : ∀ i < I₀, spurWidePricing (tray F A B d₀ w₀) i τ t c cut p Δ.card R₀ μ (b i)) (H₀ : ℕ) :
    (∑ n ∈ range H₀, (finrank Ω (U n):ℚ)) ≤ bill (tray F A B d₀ w₀) τ t c cut I₀ R₀ b - (c:ℚ) * spurSaving (tray F A B d₀ w₀) I₀ := by
  refine le_trans (sum_le_sum ?_) (spurNet_charges_sum (g.spurNet_nonneg law l hp A B d₀ w₀) hpay H₀)
  intro n _
  exact g.spurWide_level law l hp reg tag hc₀ ht hc he hY hi hprice hμ (hU n) (hon n) hend b hpay

end Iris71.Geo.Radial.Quintic
end
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71 Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω
theorem spurTotal_orthogonal {F : R} {H : Flow.Raw} {G : Root F} [Fact (Irreducible (plane F))]
    {d A B τ t c p d₀ w₀ cut R₀ I₀ : ℕ} {μ : ℚ} {P : Ideal R}
    {Δ : Finset K} {Z₅ : K → Fin 5 → Ω} {Y₂ : K → Fin 2 → Ω}
    (law : Law F (jetH H) (topH H) (botH H) G) (l : PlaneLaw P F d) {L T den num : V₃}
    (g : Data F H G (planeA F) (planeB F) L T den num) (hx : planeX F = 5) (hy : planeY F = 1) (hden : 3 ≤ degreeOf 0 den)
    
    (reg : ∀ z ∈ Δ, Regular F (jetH H) (botH H) (Z₅ z))
    (tag : ∀ z ∈ Δ, aeval (Z₅ z) (pderiv 3 F) ≠ 0)
    (hc₀ : 0 < c) (ht : t ≤ c) (hc : c ≤ τ) (he : ∀ z ∈ Δ, Z₅ z 4 = Z₅ z 3^p)
    (hY : ∀ z ∈ Δ, Y₂ z = ![Z₅ z 3,Z₅ z 0]) (hi : Set.InjOn Y₂ (Δ:Set K))
    (hprice : PointPrice Y₂ Δ μ) (hμ : 0 ≤ μ)
    (U : ℕ → System) (hU : ∀ n, U n ≤ bin (tray F A B d₀ w₀) 0 0)
    (hon : ∀ n, ∀ v ∈ U n, ∀ z ∈ Δ, WOrd (jetWeights τ t c) (Z₅ z) v (n+1))
    (hend : bin (tray F A B d₀ w₀) I₀ 0 = ⊥)
    (b : ℕ → ℕ → ℕ → ℚ)
    (hpay : ∀ i < I₀, spurWidePricing (tray F A B d₀ w₀) i τ t c cut p Δ.card R₀ μ (b i)) (H₀ : ℕ) :
    (∑ n ∈ range H₀, (finrank Ω (U n):ℚ)) ≤ bill (tray F A B d₀ w₀) τ t c cut I₀ R₀ b - (c:ℚ) * spurSaving (tray F A B d₀ w₀) I₀ := by
  obtain ⟨htop,hcop,hfull⟩ := g.free_core l hx hy
  have hp : Pivots L T den := by
    intro d w j hd
    exact Koala29.Vertical.lift_independent (d:=d) (w:=w) (j:=j) (den:=den) g.lead htop hcop
      (g.lead_bound 0) (g.top_bound 0) hfull hd hden
  exact spurTotal_pivots law l g hp reg tag hc₀ ht hc he hY hi hprice hμ U hU hon hend b hpay H₀

end Iris71.Geo.Radial.Quintic
end
