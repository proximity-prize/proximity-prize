-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Sky099
import ProximityPrize.SubmissionLower.Sky063
import ProximityPrize.SubmissionLower.North055
import ProximityPrize.SubmissionLower.Sky102

set_option autoImplicit false
set_option Elab.async true
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisEchoOutcome -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
open Echo
theorem Host.echo_graph (q : Host c E P false z g s t Γ h I D sh cv)
    (hd : z.N*Census.scale+debit z ≤ Γ.card)
    (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d)
    (ha : 1 ≤ planeA F) (hb : planeB F = 0) (hy : 1 ≤ planeY F)
    (hl : c.L₂ ≤ 272840) (hw : (c.L:ℚ) ≤ c.L₂*Plane.a θ)
    (u : InGraph P F H) : Outcome c A₀ P z := by
  obtain rfl := Pin.graph_one q.parent p u hy
  have e : Echo.Data P F := ⟨q.parent,base_dim q.parent p u hb,hv,p,ha,hb,hy,
    q.direct_width p,q.reverse_limit p⟩
  by_cases hf : Classified .full P
  · obtain ⟨_,_,hh⟩ := q.echo_dues hd e u (q.grades.full hf).1 hw
    have hu := q.refresh .full
    have hm := q.linked_min p (hy.trans p.xy)
    have hp : 0 < z.G := lt_of_lt_of_le (by norm_num [val,unit,Certificate.rat]) hm
    refine ⟨.full,hf,.linked hu.charged hm
      (hu.alloc.link_dormant hu.frame hu.charged hp rfl (hh.bill q.charged) ?_)⟩
    intro i hi ht
    obtain ⟨J,Γ',b,he⟩ := hu.linked_panel hv i hi ht
    rw [he]
    exact b.invariant p ((u.lift.fits p.free).polar p.xy hy) u.graph.law u.graph.live
  have hx : planeX F ≤ 5 := by
    by_contra! h
    exact hf (p.full (.inr (.inl ⟨hy,h⟩)))
  have hy' : planeY F = 1 := by
    by_contra h
    exact hf (p.full (.inl (by omega)))
  have hg := q.linkedG.ge.trans (Pin.G_cap q.parent p u hy' hx)
  obtain ⟨_,_,hh⟩ := q.echo_dues hd e u (hg.trans (by norm_num)) hw
  exact q.small_back (hh.low q.charged hl (e.one.trans q.linkedG.le) hg)
theorem Host.dormant (q : Host c E P false z g s t Γ h I D sh cv)
    (hd : z.N*Census.scale+debit z ≤ Γ.card)
    (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d)
    (ha : 1 ≤ planeA F) (hb : planeB F = 0) (hy : 1 ≤ planeY F)
    (hl : c.L₂ ≤ 272840) (hw : (c.L:ℚ) ≤ c.L₂*Plane.a θ)
    (r : Radial.ValuePrice) : Outcome c A₀ P z := by
  rcases p.branch q.parent.prime ((p.xy.trans (q.direct_width p)).trans_lt
      (by decide)) with h|⟨H,u⟩
  · rcases le_total z.G 530 with hg|hg
    · exact q.drowsy_proper hd hl hv p hy ha hb hg h
    by_cases hf : Classified .full P
    · exact q.drowsy_proper hd hl hv p hy ha hb ((q.grades.full hf).1.trans (by norm_num)) h
    have hx : planeX F ≤ 5 := by
      by_contra! h
      exact hf (p.full (.inr (.inl ⟨hy,h⟩)))
    have hy' : planeY F = 1 := by
      by_contra h
      exact hf (p.full (.inl (by omega)))
    exact q.echo_pair hd hv p ha hb hy' hx hg r
  exact q.echo_graph hd hv p ha hb hy hl hw u
end Iris71.Geo
end
end

/- IrisEchoLinked -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
theorem Parent.projection {axis : Bool} (hp : Parent P axis) :
    dim (planeIdeal P) = 2 ∨ (dim (planeIdeal P) = 3 ∧ ∃ F d, PlaneLaw P F d) := by
  have hl := Hollow.plane_lower hp
  have hu : dim (planeIdeal P) ≤ 3 :=
    (dim_pullback (MvPolynomial.rename planeVar : MvPolynomial (Fin 4) Ω →ₐ[Ω] R)
      hp.prime).trans hp.size.le
  by_cases h : dim (planeIdeal P) = 2
  · exact .inl h
  have he : dim (planeIdeal P) = 3 := by omega
  exact .inr ⟨he,plane_law hp.prime hp.size he⟩
theorem Host.static_link (q : Host c E P false z g s t Γ h I D sh cv)
    (hd : z.N*Census.scale+debit z ≤ Γ.card)
    (p : PlaneLaw P F d) (ha : planeA F = 0) (hb : planeB F = 0) :
    Outcome c A₀ P z := by
  have hh := static_plane_count q.packet q.tuning q.sample p.prime.ne_zero p.free
    ⟨ha,hb⟩ ((q.direct_width p).trans_lt (by decide))
    (fun _ hm => q.labels _ hm _ p.mem)
  have h₁ := (Ruling.plane_caps q.parent.size p).1
  rw [q.linkedG] at h₁
  have h₂ := pow_le_pow_left₀ (Nat.cast_nonneg _) h₁ 2
  have h₃ := (le_add_of_nonneg_right (sq_nonneg _)).trans (debit_le q.charged)
  apply q.zero_charge
  unfold Flow.curveLoss at h₃
  unfold Census.scale at hd
  linarith only [hd,hh,h₂,h₃,sq_nonneg (planeX F:ℚ)]
theorem Host.linked (q : Host c E P false z g s t Γ h I D sh cv)
    (hd : z.N*Census.scale+debit z ≤ Γ.card)
    (hl : c.L₂ ≤ 272840) (hw : (c.L:ℚ) ≤ c.L₂*Plane.a θ)
    (r : Radial.ValuePrice) (v : Slope.QuarticPrice) : Outcome c A₀ P z := by
  rcases q.parent.projection with h|⟨hv,F,d,p⟩
  · exact q.hollow h
  by_cases hb : planeB F = 0
  · by_cases ha : planeA F = 0
    · exact q.static_link hd p ha hb
    by_cases hy : planeY F = 0
    · exact q.scalar_single hd le_rfl hv p hy hb r
    exact q.dormant hd hv p (by omega) hb (by omega) hl hw r
  exact q.active hd hv p (by omega) r v
theorem Host.linked_phases (q : Host c E P false z g s t Γ h I D sh cv)
    (hd : z.N*Census.scale+debit z ≤ Γ.card) (hc : c = Dual.first ∨ c = Dual.second)
    (r : Radial.ValuePrice) (v : Slope.QuarticPrice) : Outcome c A₀ P z := by
  refine q.linked hd ?_ ?_ r v
  · rcases hc with rfl|rfl <;> decide
  rcases hc with rfl|rfl <;> norm_num [Dual.first,Dual.second,Plane.a,θ]
end Iris71.Geo
end
end

/- AtlasPowerGrowth71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Module MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K L : Type} [Field K] [Field L] [Algebra K L]
local notation "R" => MvPolynomial σ K
variable {A B : Submodule K (MvPolynomial σ K)} {φ : MvPolynomial σ K →ₐ[K] L}
variable {P : Ideal (MvPolynomial σ K)} {n : ℕ}
theorem lead_monomial (n a : ℕ) :
    Coeff (fun i : ℕ => (↑(a*i^n) : ℤ)) n ((n.factorial:ℤ)*a) := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    have h := coeff_affine ih 1 0
    convert h using 1
    · ext m; simp [pow_succ]; ring
    · simp [Nat.factorial_succ];ring
theorem growth_from_coeff {f : ℕ → ℕ} {r : ℤ}
    (hc : Coeff (fun i => ↑(f i)) n r) (hr : 0 < r) : Growth f n := by
  constructor
  · let a := r.toNat+1
    have ha : r < (n.factorial:ℤ)*a := by
      have hp : (1:ℤ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
      have hl : r < (a:ℤ) := by unfold a;omega
      exact hl.trans_le (le_mul_of_one_le_left (by positivity) hp)
    obtain ⟨k,hk⟩ := coeff_plus (lead_monomial n a) (scale_coeff hc (-1))
    obtain ⟨p,hp⟩ := eventually_positive (d:=n)
      (f:=fun i => (↑(a*i^n):ℤ)+(-1)*(f i:ℤ))
      (show ∃ k, ∀ i ≥ k, _ from ⟨k,fun i hi => by rw [hk i hi];omega⟩)
    exact ⟨p,a,fun i hi => by have := hp i hi;omega⟩
  · rintro j rfl ⟨m,b,hb⟩
    have hl := hc.compare (coeff_up (lead_monomial j b) (Nat.lt_succ_self j))
      ⟨m,fun i hi => by exact_mod_cast hb i hi⟩
    omega
end Atlas71.Multi
end
end

/- AtlasPrimeGrowth71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Module MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K L : Type} [Field K] [Field L] [Algebra K L]
local notation "R" => MvPolynomial σ K
variable {A B : Submodule K (MvPolynomial σ K)} {φ : MvPolynomial σ K →ₐ[K] L}
variable {P : Ideal (MvPolynomial σ K)} {n : ℕ}
theorem Ratios.cover (h : Ratios φ)
    {A : Submodule K L}
    (hA : (1:L) ∈ A) (vars : ∀ i, φ («X» i) ∈ A) : Cover A := by
  have hp (f : MvPolynomial σ K) : ∃ m : ℕ, φ f ∈ A^m := by
    induction f using MvPolynomial.induction_on with
    | C a =>
      refine ⟨0,?_⟩
      rw [show C a = algebraMap K (MvPolynomial σ K) a from rfl, φ.commutes]
      simp
    | add p q h1 h2 =>
      obtain ⟨m,hm⟩ := h1
      obtain ⟨n,hn⟩ := h2
      refine ⟨max m n,?_⟩
      rw [map_add]
      exact Submodule.add_mem _ (pow_inc hA (le_max_left _ _) hm) (pow_inc hA (le_max_right _ _) hn)
    | mul_X p i h1 =>
      obtain ⟨m,hm⟩ := h1
      refine ⟨m+1,?_⟩
      rw [map_mul,pow_succ]
      exact Submodule.mul_mem_mul hm (vars i)
  apply cover_from_ratios
  intro x
  obtain ⟨p,q,hq,rfl⟩ := h x
  obtain ⟨m,hm⟩ := hp p
  obtain ⟨n,hn⟩ := hp q
  refine ⟨max m n,φ q,hq,pow_inc hA (le_max_right _ _) hn,?_⟩
  rw [mul_div_cancel₀ _ hq]
  exact pow_inc hA (le_max_left _ _) hm
theorem rank_table (φ : R →ₐ[K] L) (A B : Submodule K R)
    [Module.Finite K A] [Module.Finite K B] :
    H (A.map φ.toLinearMap) (B.map φ.toLinearMap) = ranks A B (RingHom.ker φ) := by
  funext i j
  have he : Atlas71.cell (A.map φ.toLinearMap) (B.map φ.toLinearMap) (i,j) =
      (cell A B i j).map φ.toLinearMap := by
    change (A.map φ.toLinearMap)^i * (B.map φ.toLinearMap)^j = _
    rw [← scaled_plain,← scaled_plain φ B,scaled_pow,scaled_pow,scaled_prod,
        one_pow,one_pow,one_mul,scaled_plain,cell]
  rw [H,Hilb,he,ranks,col_ker]
theorem rank_col (φ : R →ₐ[K] L) (A : Submodule K R)
    (h : Good A) (i : ℕ) :
    col (RingHom.ker φ) (A^i) = term (A.map φ.toLinearMap) i := by
  have := (h.pow i).2
  rw [col_ker,term,Rk,← scaled_plain φ A,scaled_pow,one_pow,scaled_plain]
theorem prime_growth [Finite σ] [Infinite K] (φ : R →ₐ[K] L) (h : Good A) (ha : Ample A) :
    Growth (Rk (A.map φ.toLinearMap)) (dim (RingHom.ker φ)) := by
  have := h.2
  have h' := pure_symbol (RingHom.ker φ) h ha le_rfl
  simp_rw [rank_col φ A h] at h'
  apply growth_from_coeff h'
  have hp := deg_positive (RingHom.ker_isPrime φ).ne_top h ha
  rw [deg,mixed] at hp
  exact_mod_cast hp
end Atlas71.Multi
end
end

/- AtlasPrimeIndex71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Module MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K L : Type} [Field K] [Field L] [Algebra K L]
local notation "R" => MvPolynomial σ K
variable {A B : Submodule K (MvPolynomial σ K)} {φ : MvPolynomial σ K →ₐ[K] L}
variable {P : Ideal (MvPolynomial σ K)} {n : ℕ}
variable [Fintype σ] [Infinite K]
theorem geom_pair_degree (hm : Ratios φ) (ha : Ample A) (hA : Good A)
    (hB : Good B) (hx : ∀ i, MvPolynomial.X i ∈ A) (hy : ∀ i, MvPolynomial.X i ∈ B)
    {u v : ℕ} (hg : Growth (Rk (A.map φ.toLinearMap)) (u+v))
    (hd : dim (RingHom.ker φ) ≤ u+v) :
    ∃ r : ℕ, Degree (H (A.map φ.toLinearMap) (B.map φ.toLinearMap)) u v r ∧
      mixed (RingHom.ker φ) (List.replicate v B ++ List.replicate u A) = r := by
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
  have he := rank_table φ A B
  rw [he] at ht
  have h := (hk (t+k) (t+k) (by omega) (by omega)).symm.trans
    (ht _ _ (by omega) (fun _ => by omega) (fun _ => by omega))
  rw [mixed,h,Int.cast_natCast]
theorem geom_index_gen (hm : Ratios φ) (hA : Good A) (hB : Good B)
    (hx : ∀ i, MvPolynomial.X i ∈ A) (hy : ∀ i, MvPolynomial.X i ∈ B)
    (hg : Growth (Rk (A.map φ.toLinearMap)) (n+2))
    (hd : dim (RingHom.ker φ) ≤ n+2) :
    mixed (RingHom.ker φ) (List.replicate (n+2) A) *
      mixed (RingHom.ker φ) (B::B::List.replicate n A) ≤
      mixed (RingHom.ker φ) (B::List.replicate (n+1) A) ^ 2 := by
  have h₁ : (1:L) ∈ A.map φ.toLinearMap := ⟨1,hA.1,map_one φ⟩
  have h₂ : (1:L) ∈ B.map φ.toLinearMap := ⟨1,hB.1,map_one φ⟩
  have := hA.2
  have := hB.2
  have hf (u v : ℕ) := geom_pair_degree hm (ample_coords hA.1 hx) hA hB hx hy (u:=u) (v:=v)
  obtain ⟨r,hr,pr⟩ := hf (u:=n+2) (v:=0) hg hd
  obtain ⟨s,hs,ps⟩ := hf (u:=n+1) (v:=1) hg hd
  obtain ⟨t,ht,pt⟩ := hf (u:=n) (v:=2) hg hd
  have he := mixed_index h₁ h₂
    (hm.cover h₁ (fun i => Submodule.mem_map_of_mem (hx i)))
    (hm.cover h₂ (fun i => Submodule.mem_map_of_mem (hy i))) n 0 hg hr hs ht
  simp only [List.replicate_succ,List.replicate_zero,List.nil_append,List.cons_append] at pr ps pt ⊢
  rw [pr,pt,ps]
  exact_mod_cast he
theorem geom_index_any (hm : Ratios φ) (hA : Good A) (hB : Good B)
    (hx : ∀ i, MvPolynomial.X i ∈ A) (hg : Growth (Rk (A.map φ.toLinearMap)) (n+2))
    (hd : dim (RingHom.ker φ) ≤ n+2) :
    mixed (RingHom.ker φ) (List.replicate (n+2) A) *
      mixed (RingHom.ker φ) (B::B::List.replicate n A) ≤
      mixed (RingHom.ker φ) (B::List.replicate (n+1) A) ^ 2 := by
  have hy : ∀ i, MvPolynomial.X i ∈ A*B := fun i => le_prod hB.1 (hx i)
  have h := geom_index_gen hm hA (hA.mul hB) hx hy hg hd
  have hl := ProperList.replicate hA n
  have hs : dim (RingHom.ker φ) ≤ (A::List.replicate n A).length+1 := by simpa using hd
  have hb : dim (RingHom.ker φ) ≤ (B::List.replicate n A).length+1 := by simpa using hd
  have ht : dim (RingHom.ker φ) ≤ (A*B::List.replicate n A).length+1 := by simpa using hd
  simp only [List.replicate_succ] at h ⊢
  rw [mixed_mul (hl.cons (hA.mul hB)) ht hA hB,
    mixed_perm ((hl.cons (hA.mul hB)).cons hA) (by simpa using hd) (List.Perm.swap _ _ _),
    mixed_perm ((hl.cons (hA.mul hB)).cons hB) (by simpa using hd) (List.Perm.swap _ _ _),
    mixed_mul (hl.cons hA) hs hA hB,mixed_mul (hl.cons hB) hb hA hB,
    mixed_perm ((hl.cons hB).cons hA) (by simpa using hd) (List.Perm.swap _ _ _)] at h
  linarith only [h]
theorem prime_index (hp : P.IsPrime) (hA : Good A) (hB : Good B)
    (hx : ∀ i, MvPolynomial.X i ∈ A) (hd : dim P = n+2) :
    mixed P (List.replicate (n+2) A) *
      mixed P (B::B::List.replicate n A) ≤
      mixed P (B::List.replicate (n+1) A) ^ 2 := by
  have hu := prime_growth (geomPoint P) hA (ample_coords hA.1 hx)
  have h := geom_index_any (geom_ratios P) hA hB hx (n:=n)
  rw [ker_geomPoint,hd] at hu
  rw [ker_geomPoint] at h
  exact h hu hd.le
end Atlas71.Multi
end
end

/- AtlasAxisMix71 -/
section
set_option maxHeartbeats 1320000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
theorem axis_zero {A : System} (hp : Parent P true) (ha : Good A) : mixed P [T,A,T] = 0 := by
  let : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
  have hs := seed_other hp.seeds
  have hm := generic_dimension slotsT hp.prime (independent_slotsT hp.prime hs)
  rw [hp.size,Fintype.card_fin] at hm
  have hj : dim (P.map (generic slotsT Ω)) ≤ 2 := by omega
  have h₁ := ha.change_system (Generic 1) (generic slotsT Ω)
  have he := mixed_pow (l:=[liftSystem (Generic 1) (generic slotsT Ω) A])
    (by simpa [ProperList] using h₁) hj (standard_good (Fin 4) (Generic 1)) 0
  rw [pow_zero,Nat.cast_zero,zero_mul] at he
  rw [rotate3 hp.size.le T_good ha T_good,rotate3 hp.size.le ha T_good T_good,
    mixed_slotsT hp.prime hs ((proper1 ha).cons T_good)
      (by simp [hp.size]),List.map_cons,List.map_cons,List.map_nil,T_image,he]
theorem axis_cross (hp : Parent P true) :
    mixed P [«Y»,T,S] = mixed P [«Y»,S,T] :=
  mixed_perm ((repeat_pair T_good S_good).cons jet_good) hp.size.le
    ((List.Perm.swap S T []).cons _)
theorem axis_seed_s (hp : Parent P true) :
    mixed P [S,wideBox,wideBox] = 88024^2*(degreeI P + 2*Dual.B*degreeG P) := by
  have hv := jet_good.mul (T_good.pow 262360)
  rw [other_face,full_seed S_good hv S_good hp.size,
    rotate3 hp.size.le hv S_good S_good,rotate3 hp.size.le S_good S_good hv,
    edge_square hp.prime hp.size (seed_first hp.seeds) hv,
    edge_square hp.prime hp.size (seed_first hp.seeds) S_good,
    rotate3 hp.size.le hv hv S_good,rotate3 hp.size.le hv S_good hv,
    full_seed S_good jet_good T_good hp.size,seeds_right hp.prime hp.size hp.seeds,
    degreeI,degreeG,Dual.B]
  push_cast
  ring
theorem axis_seed_t (hp : Parent P true) :
    mixed P [T,wideBox,wideBox] = 88024^2*(degreeJ P + 2*Dual.A*degreeG P) := by
  have hv := jet_good.mul (S_good.pow 3042400)
  rw [full_face,full_seed T_good hv T_good hp.size,
    rotate3 hp.size.le hv T_good T_good,rotate3 hp.size.le T_good T_good hv,
    axis_zero hp hv,axis_zero hp T_good,
    rotate3 hp.size.le hv hv T_good,rotate3 hp.size.le hv T_good hv,
    full_seed T_good jet_good S_good hp.size,
    rotate3 hp.size.le S_good T_good S_good,rotate3 hp.size.le T_good S_good S_good,
    seeds_left hp.prime hp.size hp.seeds,axis_cross hp,
    degreeJ,degreeG,Dual.A]
  push_cast
  ring
end Iris71.Geo
end
end

/- AtlasAxisIndex71 -/
section
set_option maxHeartbeats 1320000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
theorem axis_subset : «Y» ≤ wideBox := by
  intro f hf
  obtain ⟨h₁,h₂,h₃⟩ := (box_mem slots).mp hf
  apply (box_mem slots).mpr
  exact ⟨h₁,h₂,fun i => (h₃ i).trans (by fin_cases i <;> exact Nat.zero_le _)⟩
theorem axis_double (hp : Parent P true) :
    2*88024*degreeG P ≤ mixed P [S*T,S*T,wideBox] := by
  have hd := hp.size.le
  have hg := S_good.mul T_good
  have he := mixed_mono (repeat_pair hg hg) hd jet_good (show Good wideBox from padded_good ..)
    axis_subset
  rw [rotate3 hd jet_good hg hg,rotate3 hd (show Good wideBox from padded_good ..) hg hg] at he
  apply le_trans _ he
  rw [mixed_mul (repeat_pair hg jet_good) hd S_good T_good,rotate3 hd S_good hg jet_good,
    rotate3 hd T_good hg jet_good,mixed_mul (repeat_pair jet_good S_good) hd S_good T_good,
    mixed_mul (repeat_pair jet_good T_good) hd S_good T_good,
    rotate3 hd T_good jet_good S_good,rotate3 hd S_good jet_good T_good,axis_cross hp,degreeG]
  linarith only [mixed_nonneg (I:=P) ((repeat_pair jet_good S_good).cons S_good) hd,
    mixed_nonneg (I:=P) ((repeat_pair jet_good T_good).cons T_good) hd]
def thirdJet (P : Ideal R) : ℚ := mixed P [«Y»,«Y»,«Y»]/88024^3
theorem axis_index (hp : Parent P true) (h : 0 ≤ degreeG P) :
    thirdJet P * (2*degreeG P) ≤
      (degreeI P + degreeJ P + 2*(Dual.A+Dual.B)*degreeG P)^2 := by
  have hv : Good wideBox := padded_good ..
  have he := prime_index hp.prime hv (S_good.mul T_good) (padded_coords slots Ω Atlas71.Physical.limits)
    (n:=1) hp.size
  change mixed P [wideBox,wideBox,wideBox] * mixed P [S*T,S*T,wideBox] ≤
    mixed P [S*T,wideBox,wideBox]^2 at he
  rw [mixed_mul (repeat_pair hv hv) hp.size.le S_good T_good,
    axis_seed_s hp,axis_seed_t hp] at he
  have hm := deg_mono P jet_good hv axis_subset
  rw [deg,deg,hp.size] at hm
  have hl := mul_le_mul hm (axis_double hp) (by positivity)
    (mixed_nonneg ((repeat_pair hv hv).cons hv) hp.size.le)
  change mixed P [«Y»,«Y»,«Y»] * _ ≤ mixed P [wideBox,wideBox,wideBox] * _ at hl
  unfold thirdJet
  linarith only [he,hl]
end Iris71.Geo
end
end

/- AtlasAxisSeed71 -/
section
set_option maxHeartbeats 1320000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
theorem axis_dependent (hp : P.IsPrime) (hd : dim P = 2) (hi : seedIdeal P ≠ ⊥) :
    surfaceN P = 0 := by
  let π : MvPolynomial (Fin 2) Ω →ₐ[Ω] R := MvPolynomial.rename (seedSlot slots)
  let W (i : Fin 2) := varied Ω (MvPolynomial.X i : MvPolynomial (Fin 2) Ω)
  have hw (i : Fin 2) : Good (W i) := varied_good _
  have ht : (seedIdeal P).IsPrime := hp.comap _
  have hv := dim_strict (show (⊥ : Ideal (MvPolynomial (Fin 2) Ω)).IsPrime from inferInstance)
    (bot_lt_iff_ne_bot.mpr hi) ht.ne_top
  rw [dim_zero_ideal,Fintype.card_fin] at hv
  have hl : ProperList [W 0,W 1] :=
    ((show ProperList [] from by simp [ProperList]).cons (hw 1)).cons (hw 0)
  have he := projection_drop hp π _ hl hd.le hv
  have eq (i : Fin 2) : carry π (W i) = varied Ω (MvPolynomial.X (seedSlot slots i) : R) := by
    unfold carry W varied π
    rw [Submodule.map_span]
    simp only [Set.image_insert_eq,Set.image_singleton,AlgHom.toLinearMap_apply,
      map_one,MvPolynomial.rename_X]
  simp only [List.map_cons,List.map_nil,eq] at he
  rw [surfaceN,S_varied,T_varied]
  exact he
theorem axis_edges (hp : P.IsPrime) (hd : dim P = 2) (hi : seedIdeal P ≠ ⊥) :
    edgeCost S P 1 = surfaceH P ∧ edgeCost T P 1 = surfaceJ P := by
  have hs : mixed P [S,S] = 0 := by rw [S_varied,square_null hp hd.le]
  have ht : mixed P [T,T] = 0 := by rw [T_varied,square_null hp hd.le]
  have hn : mixed P [S,T] = 0 := axis_dependent hp hd hi
  have hn' : mixed P [T,S] = 0 :=
    (mixed_perm (repeat_pair T_good S_good) hd.le (List.Perm.swap _ _ _)).trans hn
  simp only [edgeCost,List.replicate_succ,List.replicate_zero,pow_one,surfaceH,surfaceJ]
  constructor
  · rw [other_face,single_seed S_good (jet_good.mul (T_good.pow _)) S_good hd,
      mixed_plus (proper1 S_good) hd.le jet_good T_good,hs,hn',mul_zero,mul_zero,add_zero,add_zero]
  rw [full_face,single_seed T_good (jet_good.mul (S_good.pow _)) T_good hd,
    mixed_plus (proper1 T_good) hd.le jet_good S_good,ht,hn,mul_zero,mul_zero,add_zero,add_zero]
end Iris71.Geo
end
end

/- AtlasAxisArea71 -/
section
set_option maxHeartbeats 1320000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
def secondJet (P : Ideal R) : ℚ := mixed P [«Y»,«Y»]/88024^2
theorem secondJet_nn (hd : dim P = 2) : 0 ≤ secondJet P :=
  div_nonneg (mixed_nonneg (repeat_pair jet_good jet_good) hd.le) (by positivity)
theorem axis_area (hp : P.IsPrime) (hd : dim P = 2) (hi : seedIdeal P ≠ ⊥) :
    area5 P 2 = secondJet P + 2*Dual.A*surfaceH P + 2*Dual.B*surfaceJ P := by
  have hw : Good wideBox := padded_good ..
  have h₁ := (axis_edges hp hd hi).1
  have h₂ := (axis_edges hp hd hi).2
  simp only [edgeCost,List.replicate_succ,List.replicate_zero,pow_one,surfaceH,surfaceJ] at h₁ h₂
  have he : mixed P [wideBox,wideBox] = mixed P [«Y»,wideBox]+
      3042400*mixed P [S,wideBox]+262360*mixed P [T,wideBox] := by
    conv_lhs => arg 2; lhs; rw [full_face]
    rw [mixed_plus (proper1 hw) hd.le (jet_good.mul (S_good.pow _)) T_good,
      mixed_plus (proper1 hw) hd.le jet_good S_good]
    push_cast
    rfl
  have ht : mixed P [«Y»,wideBox] = mixed P [«Y»,«Y»]+3042400*mixed P [«Y»,S]+262360*mixed P [«Y»,T] := by
    rw [full_face,single_seed jet_good (jet_good.mul (S_good.pow _)) T_good hd,
      mixed_plus (proper1 jet_good) hd.le jet_good S_good,
      mixed_perm (repeat_pair S_good jet_good) hd.le (List.Perm.swap _ _ _)]
    push_cast
    rfl
  rw [area5,deg,hd,secondJet,surfaceH,surfaceJ,Dual.A,Dual.B]
  simp only [List.replicate_succ,List.replicate_zero]
  linarith only [he,ht,h₁,h₂]
end Iris71.Geo
end
end

/- AtlasAxisThin71 -/
section
set_option maxHeartbeats 1320000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
def axisBill (u : ℚ) (P : Ideal R) :=
  u*Census.p*surfaceH P + surfaceN P + 800000*surfaceJ P + 38*secondJet P
theorem bill_loss {u : ℚ} (hd : dim P = 2) (hu : 0 ≤ u) :
    surfaceLoss P ≤ axisBill u P := by
  have hl := mul_nonneg (mul_nonneg hu (show 0 ≤ Census.p by norm_num [Census.p])) (surfaceH_nn hd.le)
  rw [surfaceLoss,axisBill]
  linarith only [hl,secondJet_nn hd]
theorem axis_thin {u : ℚ} (hu : 7 ≤ u) (hp : P.IsPrime) (hd : dim P = 2)
    (hi : seedIdeal P ≠ ⊥) (hj : surfaceJ P ≤ 3490000) (hz : On g s P Γ) :
    (Γ.card:ℚ) ≤ axisBill u P := by
  have h₀ : 0 ≤ axisBill u P :=
    (surfaceLoss_nn hd.le).trans (bill_loss hd (by linarith only [hu]))
  have e := axis_edges hp hd hi
  have h₁ := surfaceH_nn hd.le
  have h₂ := surfaceJ_nn hd.le
  have h₃ := secondJet_nn hd
  have h₄ := surfaceN_nn hd.le
  have h₅ := mul_le_mul_of_nonneg_right hu h₁
  unfold axisBill Census.p
  by_cases hn : Nonconstant P 3
  · by_cases ht : pEquation ∈ P
    · rcases Γ.eq_empty_or_nonempty with rfl|⟨v,hv⟩
      · simp only [Finset.card_empty,Nat.cast_zero]; exact h₀
      have hm : P ≤ stamp g s v := fun _ hh => hz v hv _ hh
      have he := graph_minimum hp (d:=1) hd hn ht hm
      rw [e.2,pow_one] at he
      norm_num [p7000] at he
      linarith only [he,hj]
    have he := edge_charge hp (d:=1) hd hi ht hz
    rw [e.1,e.2,pow_one] at he
    norm_num [p7000] at he
    linarith only [he,h₁,h₂,h₃,h₄,h₅]
  have hh := area5_floor hp hd
  rw [axis_area hp hd hi,Dual.A,Dual.B] at hh
  linarith only [hh,single_s hz hn,h₁,h₂,h₃,h₄,h₅]
end Iris71.Geo
end
end

/- AtlasAxisRead71 -/
section
set_option maxHeartbeats 1320000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
variable {J : Ideal R} {Q N D₀ : R}
def AxisRead (P : Ideal R) (F : R) (w : ℚ) : Prop :=
  ∀ Q N D₀, Flow.Probe P F Q N D₀ → Q ∉ P →
    ∀ J : Ideal R, J.IsPrime → dim J = 2 → P ≤ J → Q ∈ J → seedIdeal J = ⊥ →
      ∃ k : Bool, Reading (projected k J) w
theorem axis_read_low (hp : Parent P true) (p : PlaneLaw P F d)
    (hx : planeX F ≤ 5) (hy : planeY F = 1) :
    AxisRead P F (2*degreeG P/θ) := by
  intro Q N D₀ r hn J hj hJ hl hm hi
  have hr := p.proper hp.prime hp.size hp.seeds r.polar hn hj hJ hl hm (projected_N hj hJ hi false)
  have he := (p.exactG hp.size).ge
  rw [hy,Nat.cast_one] at hr he
  have h₀ := p.one_le hp.size (by omega)
  have h₁ := hr.low_degree Dual.slope (by exact_mod_cast (show planeX F ≤ 6 by omega)) he
  refine ⟨false,reading_value ?_ (h₁.trans (le_add_of_nonneg_right zero_le_one))⟩
  unfold θ
  linarith only [h₀]
theorem axis_read_high (hp : Parent P true) (p : PlaneLaw P F d) (hy : 1 ≤ planeY F)
    (hy' : 2 ≤ planeY F ∨ 6 ≤ planeX F) :
    AxisRead P F (degreeG P/Plane.a θ) := by
  intro Q N D₀ r hn J hj hJ hl hm hi
  have hr := p.proper hp.prime hp.size hp.seeds r.polar hn hj hJ hl hm (projected_N hj hJ hi true)
  refine ⟨true,plane_reading hi p.prime (hl p.mem) p.free hy (hr.high Dual.slope ?_ (p.exactG hp.size).ge)⟩
  exact_mod_cast (show 2 ≤ planeY F ∨ 4 ≤ planeX F by omega)
end Iris71.Geo
end
end

/- AtlasAxisRate71 -/
section
set_option maxHeartbeats 1320000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
variable {J : Ideal R} {w u v a b r : ℚ}
structure AxisRate (w u : ℚ) : Prop where
  positive : 0 < 101/100*w
  ceiling : 101/100*w ≤ 3252
  seven : 7 ≤ u
  pay : 101/100*w ≤ reciprocal (72835*(101/100*w))*u
theorem axis_rate (hv : 1 ≤ v) (ha : v ≤ a) (hb : 0 < b) (hr : 7 ≤ r)
    (h₁ : 101/100*b*a ≤ 3252)
    (h₂ : 101/100*b ≤ reciprocal (72835*(101/100*b*a))*r) :
    AxisRate (b*v) (r*v) := by
  have h₀ : 0 < v := by linarith only [hv]
  have hr' : 0 < r := by linarith only [hr]
  have hl := mul_le_mul_of_nonneg_left ha (show (0:ℚ) ≤ 101/100*b by positivity)
  rw [mul_assoc (101/100:ℚ) b v] at hl
  refine ⟨by positivity,hl.trans h₁,hr.trans (le_mul_of_one_le_right hr'.le hv),?_⟩
  have he := reciprocal_anti (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℚ) ≤ 72835))
  rw [←mul_assoc,←mul_assoc _ r]
  rw [←mul_assoc (101/100:ℚ) b v] at he
  exact mul_le_mul_of_nonneg_right (h₂.trans (mul_le_mul_of_nonneg_right he hr'.le)) h₀.le
theorem axis_rate_low (hv : 1 ≤ v) (ha : v ≤ 228) :
    AxisRate (2*v/θ) (105*v) := by
  rw [show 2*v/θ = 2/θ*v by ring]
  apply axis_rate hv ha <;> norm_num [θ,reciprocal,max_def,min_def]
theorem axis_rate_front (hv : 1 ≤ v) (ha : v ≤ 93) :
    AxisRate (2*v/θ) (64*v) := by
  rw [show 2*v/θ = 2/θ*v by ring]
  apply axis_rate hv ha <;> norm_num [θ,reciprocal,max_def,min_def]
theorem axis_rate_full (hv : 1 ≤ v) (ha : v ≤ 28) :
    AxisRate (v/Plane.a θ) (34*v) := by
  rw [show v/Plane.a θ = 1/Plane.a θ*v by ring]
  apply axis_rate hv ha <;> norm_num [Plane.a,θ,reciprocal,max_def,min_def]
theorem AxisRate.price (r : AxisRate w u) (hc : c.L ≤ 72835)
    {D : Sheet} (hd : D.Span c (val 101000000*w)) :
    D.N*Census.scale ≤ u*Census.p*D.H := by
  rw [Sheet.Span,show val 101000000 = 101/100 by norm_num [val,Certificate.rat,unit]] at hd
  have hw := r.positive
  have hp := r.pay
  have hL : (c.L:ℚ) ≤ 72835 := by exact_mod_cast hc
  have h₁ := reciprocal_anti (mul_le_mul_of_nonneg_right hL hw.le)
  have hu : 0 ≤ u := by linarith only [r.seven]
  have h₂ := hp.trans (mul_le_mul_of_nonneg_right h₁ hu)
  have h₃ : 0 < reciprocal (↑c.L * (101/100*w)) := by
    by_contra! hh
    exact (not_lt_of_ge (h₂.trans (mul_nonpos_of_nonpos_of_nonneg hh hu))) hw
  apply le_of_mul_le_mul_left _ h₃
  rw [←mul_assoc _ D.N _,←mul_assoc _ (u*Census.p) _,←mul_assoc _ u Census.p]
  exact hd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ Census.p_pos.le) D.height)
end Iris71.Geo
end
end

/- AtlasAxisFlat71 -/
section
set_option maxHeartbeats 1320000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
variable {J : Ideal R} {w u : ℚ} {Q N D₀ : R}
theorem Host.axis_piece (q : Host c E P true z g s t Γ h I D sh cv)
    (hr : AxisRead P F w) (r : AxisRate w u)
    (p : Flow.Probe P F Q N D₀) (hn : Q ∉ P)
    (hj : J.IsPrime) (hJ : dim J = 2) (hl : P ≤ J) (hm : Q ∈ J)
    (hj' : surfaceJ J ≤ 3490000) (hn' : surfaceN J < p7000)
    (Δ : Finset K) (hΔ : Δ ⊆ Γ) (hz : On g s J Δ) : (Δ.card:ℚ) ≤ axisBill u J := by
  by_cases hi : seedIdeal J = ⊥
  · obtain ⟨k,hk⟩ := hr Q N D₀ p hn J hj hJ hl hm hi
    have hq := r.price q.price
      (hk.flat hj hJ hi hj' hn' hz q.packet q.tuning (hΔ.trans q.sample) q.price r.ceiling)
    change _ ≤ u*Census.p*surfaceH J at hq
    apply (sheet_count J hJ.le Δ.card).trans
    rw [surfaceLoss,axisBill]
    linarith only [hq,secondJet_nn hJ]
  exact axis_thin r.seven hj hJ hi hj' hz
def axisPairSum (L : List (Ideal R)) (A B : System) :=
  (L.map (fun J => mixed J [A,B])).sum
theorem axis_list (L : List (Ideal R)) (u : ℚ) :
    (L.map (axisBill u)).sum =
      u*Census.p*(axisPairSum L «Y» S/88024) + axisPairSum L S T +
        800000*(axisPairSum L «Y» T/88024)+38*(axisPairSum L «Y» «Y»/88024^2) := by
  induction L with
  | nil => simp [axisPairSum]
  | cons J L ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    simp only [axisBill,axisPairSum,surfaceN,surfaceH,surfaceJ,secondJet,List.map_cons,List.sum_cons]
    ring
end Iris71.Geo
end
end

/- AtlasAxisCuts71 -/
section
set_option maxHeartbeats 1320000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
variable {Q N D₀ : R} {k : ℚ} {L : List (Ideal R)}
structure AxisSums (L : List (Ideal R)) (P : Ideal R) (F : R) (k : ℚ) : Prop where
  count : axisPairSum L S T ≤ k*degreeG P
  front : axisPairSum L «Y» S/88024 ≤ k*degreeI P+planeB F*degreeG P
  reverse : axisPairSum L «Y» T/88024 ≤ k*degreeJ P+planeA F*degreeG P
  jets : axisPairSum L «Y» «Y»/88024^2 ≤ k*thirdJet P+planeA F*degreeI P+planeB F*degreeJ P
theorem axis_sums (hp : Parent P true) (r : Flow.Probe P F Q N D₀) (q : Divisor P Q 2 L)
    {v : ℚ} (hx : θ*(planeX F:ℚ) ≤ v) (hy : (planeY F:ℚ)+1 ≤ v) :
    AxisSums L P F (v/θ) := by
  have hd := hp.size.le
  have hy' : (↑(planeY F+1):ℚ) ≤ v := by simpa using hy
  have ht (A B : System) (ha : Good A) (hb : Good B) :
      axisPairSum L A B ≤ v/θ*(mixed P [«Y»,A,B]/88024)+
        ((planeA F:ℚ)*mixed P [S,A,B]+(planeB F:ℚ)*mixed P [T,A,B]) :=
    (q.globals _ _ (repeat_pair ha hb) rfl (budget_good ..) r.polar.budget).trans
      (budget_bound (repeat_pair ha hb) hd hx hy' _ _)
  constructor
  · have hq := ht S T S_good T_good
    rw [seeds_left hp.prime hp.size hp.seeds,seeds_right hp.prime hp.size hp.seeds,
      mul_zero,mul_zero,zero_add,add_zero] at hq
    exact hq
  · have hq := ht «Y» S jet_good S_good
    rw [edge_square hp.prime hp.size (seed_first hp.seeds) jet_good,rotate3 hd T_good jet_good S_good] at hq
    rw [degreeI,degreeG]
    linarith only [hq]
  · have hq := ht «Y» T jet_good T_good
    rw [axis_zero hp jet_good,rotate3 hd S_good jet_good T_good,axis_cross hp] at hq
    rw [degreeJ,degreeG]
    linarith only [hq]
  have hq := ht «Y» «Y» jet_good jet_good
  rw [rotate3 hd S_good jet_good jet_good,rotate3 hd T_good jet_good jet_good] at hq
  rw [thirdJet,degreeI,degreeJ]
  linarith only [hq]
end Iris71.Geo
end
end

/- AtlasAxisBound71 -/
section
set_option maxHeartbeats 1320000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
structure AxisBounds (P : Ideal R) (F : R) : Prop where
  one : 1 ≤ degreeG P
  width : degreeG P ≤ 228
  front : 0 ≤ degreeI P
  reverse : 0 ≤ degreeJ P
  maxI : degreeI P ≤ 1200
  maxJ : degreeJ P ≤ 14550
  seedA : (planeA F:ℚ) ≤ 11800
  paired : (planeA F:ℚ)*degreeG P ≤ 11800*93
  seedB : (planeB F:ℚ) ≤ 183/100*degreeI P
theorem height_axis {b : ℕ} {y : ℚ} (hd : 1 ≤ d)
    (h : (2*θ-θ^2)*((d:ℚ)*b) ≤ y) : (b:ℚ) ≤ 183/100*y := by
  have hb := Nat.cast_nonneg (α:=ℚ) b
  have hk := le_mul_of_one_le_left hb (show (1:ℚ) ≤ d by exact_mod_cast hd)
  unfold θ at h
  linarith only [h,hb,hk]
theorem Host.axis_bounds (q : Host c E P true z g s t Γ h I D sh cv)
    (he : 1496/100 ≤ E) (hv : dim (planeIdeal P) = 3)
    (p : PlaneLaw P F d) (hy : 1 ≤ planeY F) : AxisBounds P F := by
  have ha := height_axis p.pos (p.lowerJ q.parent.prime q.parent.size hv)
  have hb := height_axis p.pos (p.lowerI q.parent.prime q.parent.size hv)
  have hi : 0 ≤ degreeI P := by linarith only [hb,Nat.cast_nonneg (α:=ℚ) (planeB F)]
  have hj : 0 ≤ degreeJ P := by linarith only [ha,Nat.cast_nonneg (α:=ℚ) (planeA F)]
  have hg := p.one_le q.parent.size hy
  have hg' := q.axisG
  have hi' := q.axisI
  have hj' := q.axisJ
  rw [Entry.I,Dual.B] at hi'
  rw [Entry.R,Dual.A] at hj'
  have h₁ := mul_le_mul_of_nonneg_right he hi
  have h₂ := mul_le_mul_of_nonneg_right he hj
  have hA : (planeA F:ℚ) ≤ 11800 := by
    by_cases h : 500 ≤ planeA F
    · linarith only [q.grades.back (p.back h),q.charged.degree,ha,h₂,hj']
    exact_mod_cast (show planeA F ≤ 11800 by omega)
  refine ⟨hg,?_,hi,hj,?_,?_,hA,?_,hb⟩
  · linarith only [q.grades.H,q.charged.front,hg',mul_le_mul_of_nonneg_right he (degreeG_nn q.parent)]
  · linarith only [q.grades.H,q.charged.degree,h₁,hi']
  · linarith only [q.grades.J,q.charged.degree,h₂,hj']
  by_cases h : 500 ≤ planeA F
  · have hv : degreeG P ≤ 93 := by
      linarith only [q.grades.back (p.back h),q.charged.reverseHalf,hg',
        mul_le_mul_of_nonneg_right he (degreeG_nn q.parent)]
    exact mul_le_mul hA hv (degreeG_nn q.parent) (by norm_num)
  have hs : (planeA F:ℚ) ≤ 500 := by exact_mod_cast (show planeA F ≤ 500 by omega)
  have hv : degreeG P ≤ 228 := by
    linarith only [q.grades.H,q.charged.front,hg',mul_le_mul_of_nonneg_right he (degreeG_nn q.parent)]
  exact (mul_le_mul hs hv (degreeG_nn q.parent) (by norm_num)).trans (by norm_num)
end Iris71.Geo
end
end

/- AtlasAxisExtra71 -/
section
set_option maxHeartbeats 1320000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
variable {k u : ℚ} {L : List (Ideal R)}
theorem AxisBounds.jets (b : AxisBounds P F) (hp : Parent P true) :
    thirdJet P ≤ 150000000 := by
  have h₀ := degreeG_nn hp
  have hl : 0 ≤ degreeI P+degreeJ P+2*(Dual.A+Dual.B)*degreeG P :=
    add_nonneg (add_nonneg b.front b.reverse) (mul_nonneg
      (by norm_num [Dual.A,Dual.B]) h₀)
  have hu : degreeI P+degreeJ P+2*(Dual.A+Dual.B)*degreeG P ≤ 16000+75*degreeG P := by
    rw [Dual.A,Dual.B]; linarith only [b.maxI,b.maxJ,h₀,b.width]
  have hh := (axis_index hp h₀).trans (sq_le_sq' (by linarith only [hl,hu]) hu)
  apply le_of_mul_le_mul_right _ (show 0 < 2*degreeG P by linarith only [b.one])
  linarith only [hh,mul_le_mul_of_nonneg_right b.width h₀,b.one]
structure AxisExtra (L : List (Ideal R)) : Prop where
  count : axisPairSum L S T ≤ 20520
  reverse : axisPairSum L «Y» T/88024 ≤ 3490000
  jets : axisPairSum L «Y» «Y»/88024^2 ≤ 14000000000
theorem AxisSums.extra (h : AxisSums L P F k) (b : AxisBounds P F)
    (hp : Parent P true) (hk : 0 ≤ k) (hk' : k ≤ 90) : AxisExtra L := by
  have hs : (planeB F:ℚ) ≤ 2200 := by linarith only [b.seedB,b.maxI]
  constructor
  · exact h.count.trans ((mul_le_mul hk' b.width (degreeG_nn hp) (by norm_num)).trans (by norm_num))
  · linarith only [h.reverse,mul_le_mul hk' b.maxJ b.reverse (by norm_num),
      b.paired]
  linarith only [h.jets,mul_le_mul hk' (b.jets hp)
    (show 0 ≤ thirdJet P from div_nonneg
      (mixed_nonneg ((repeat_pair jet_good jet_good).cons jet_good) hp.size.le) (by norm_num)) (by norm_num),
    mul_le_mul b.seedA b.maxI b.front (by norm_num),mul_le_mul hs b.maxJ b.reverse (by norm_num)]
theorem AxisExtra.total (e : AxisExtra L) (h : AxisSums L P F k) (hu : 0 ≤ u) :
    (L.map (axisBill u)).sum ≤
      u*Census.p*(k*degreeI P+planeB F*degreeG P)+3500000000000 := by
  rw [axis_list]
  linarith only [e.count,e.reverse,e.jets,
    mul_le_mul_of_nonneg_left h.front (mul_nonneg hu Census.p_pos.le)]
end Iris71.Geo
end
end

/- AtlasAxisSum71 -/
section
set_option maxHeartbeats 1320000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
variable {w u v : ℚ} {L : List (Ideal R)} {J : Ideal R}
theorem AxisExtra.piece (a : AxisExtra L) (hd : ∀ J ∈ L, dim J = 2) (hj : J ∈ L) :
    surfaceJ J ≤ 3490000 ∧ surfaceN J < p7000 := by
  constructor
  · have h₀ := list_bound (f:=fun C => mixed C [«Y»,T]) hj
      (fun C hc => mixed_nonneg (repeat_pair jet_good T_good) (hd C hc).le)
    exact (div_le_div_of_nonneg_right h₀ (by norm_num : (0:ℚ) ≤ 88024)).trans a.reverse
  have h₀ := list_bound (f:=fun C => mixed C [S,T]) hj
    (fun C hc => mixed_nonneg (repeat_pair S_good T_good) (hd C hc).le)
  exact (h₀.trans a.count).trans_lt (by norm_num [p7000])
theorem Host.axis_sum (q : Host c E P true z g s t Γ h I D sh cv)
    (p : PlaneLaw P F d) (hy : 1 ≤ planeY F) (hn : ParentProbe P F)
    (b : AxisBounds P F) (hr : AxisRead P F w) (r : AxisRate w u)
    (hx : θ*(planeX F:ℚ) ≤ v) (hy' : (planeY F:ℚ)+1 ≤ v) (hv : v/θ ≤ 90) :
    z.N*Census.scale ≤ u*Census.p*(v/θ*degreeI P+planeB F*degreeG P)+3500000000000 := by
  obtain ⟨Q,N,D₀,a,hn⟩ := hn hy
  have hp := q.parent
  obtain ⟨L,hL⟩ := proper_cut hp.prime hn (show dim P = 2+1 from hp.size)
  have hs := axis_sums hp a hL hx hy'
  have h₀ : 0 ≤ v := by linarith only [hy',Nat.cast_nonneg (α:=ℚ) (planeY F)]
  have he := hs.extra b hp (div_nonneg h₀ θ_pos.le) hv
  apply q.number.trans
  apply le_trans _ (he.total hs (by linarith only [r.seven]))
  have hl := div_sum hL hp.prime hp.size hn q.labels
    (fun x hx' => a.eval p.free g s x (q.labels x hx' _ p.mem)) (x:=1) zero_le_one
    (price:=axisBill u)
  rw [one_mul] at hl
  apply hl
  intro J hJ Δ hΔ hz
  obtain ⟨hj,hj₁,hj₂,hj₃⟩ := hL.has J hJ
  obtain ⟨ht,hk⟩ := he.piece (fun M hM => (hL.has M hM).2.2.2) hJ
  rw [one_mul]
  exact q.axis_piece hr r a hn hj hj₃ hj₁ hj₂ ht hk Δ hΔ hz
end Iris71.Geo
end
end

/- AtlasAxisRoom71 -/
section
set_option maxHeartbeats 1320000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
variable {a b v u k i y : ℚ}
structure AxisRoom (v i y : ℚ) : Prop where
  one : 1 ≤ v
  front : 0 ≤ i
  spare : 149/20*v ≤ y
  price : i ≤ 4/5*(y-149/20*v)
theorem Host.axis_room (q : Host c E P true z g s t Γ h I D sh cv)
    (he : 1496/100 ≤ E) (b : AxisBounds P F) :
    AxisRoom (degreeG P) (degreeI P) z.H := by
  have h₀ := q.axisI
  rw [Entry.I,Dual.B] at h₀
  have h₁ := mul_le_mul_of_nonneg_right he b.front
  have h₂ := mul_le_mul_of_nonneg_right he (degreeG_nn q.parent)
  have h₃ := q.charged.front
  rw [q.axisG] at h₃ h₀
  exact ⟨b.one,b.front,by linarith only [h₂,h₃,b.one],by linarith only [h₀,h₁,h₂,h₃,b.one,b.front]⟩
theorem AxisRoom.low (q : AxisRoom v i y) : 7 ≤ y :=
  by linarith only [q.one,q.spare]
theorem AxisRoom.prod (q : AxisRoom v i y) : v*i ≤ 27/1000*y^2 := by
  have hv : 0 ≤ v := by linarith only [q.one]
  linarith only [mul_le_mul_of_nonneg_left q.price hv,sq_nonneg (y-149/10*v),sq_nonneg y]
theorem AxisRoom.cap (q : AxisRoom v i y) (h : y ≤ 1500) (hv : 1496/100*v ≤ 2*y) : v ≤ 228 :=
  by linarith only [h,hv]
theorem axis_base_a (q : AxisRoom v i y) (h₁ : 43/5*v ≤ y) (h₂ : i ≤ 69/100*(y-43/5*v)) (hb : b ≤ 18)
    (h : u*Census.scale ≤ 105*v*Census.p*(2/θ*i+b*v)+3500000000000) :
    u ≤ val 8400*(y+35)*y := by
  have hv : 0 ≤ v := by linarith only [q.one]
  have hy : 0 ≤ y := by linarith only [q.low]
  have hm : 2/θ*i+b*v ≤ 421/100*y-18*v := by
    rw [θ]; linarith only [mul_le_mul_of_nonneg_right hb hv,h₁,h₂,hv]
  have hp := mul_le_mul_of_nonneg_left hm hv
  norm_num [val,Certificate.rat,unit,Census.p,Census.scale] at h ⊢
  linarith only [h,hp, sq_nonneg (421*y-3600*v),q.low,sq_nonneg y]
theorem axis_base_b (q : AxisRoom v i y) (hb : b ≤ 18)
    (h : u*Census.scale ≤ 105*v*Census.p*(2/θ*i+b*v)+3500000000000) :
    u ≤ val 12700*(y+35)*y := by
  have hv : 0 ≤ v := by linarith only [q.one]
  have hy : 0 ≤ y := by linarith only [q.low]
  have hm : 2/θ*i+b*v ≤ 49/10*y-18*v := by
    rw [θ]; linarith only [mul_le_mul_of_nonneg_right hb hv,q.spare,q.price,hv]
  have hp := mul_le_mul_of_nonneg_left hm hv
  norm_num [val,Certificate.rat,unit,Census.p,Census.scale] at h ⊢
  linarith only [h,hp,sq_nonneg (49*y-360*v),q.low,sq_nonneg y]
end Iris71.Geo
end
end

/- AtlasAxisHeavy71 -/
section
set_option maxHeartbeats 1320000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
variable {a b v u k i y n x : ℚ}
theorem axis_heavy (q : AxisRoom v i y) (hx : y ≤ x)
    (h : n*Census.scale ≤ u*v*Census.p*(k*i+b*v)+3500000000000)
    (h₁ : u*(k*i+b*v) ≤ (380+167*v)*i) :
    n ≤ val 157*(x+38)^2*y := by
  have hv : 0 ≤ v := by linarith only [q.one]
  have hy : 0 ≤ y := by linarith only [q.low]
  have ht : 380+167*v ≤ 45/2*(x+38) := by linarith only [q.spare,hx,hv]
  have hp := mul_le_mul_of_nonneg_left h₁ hv
  have h₂ := mul_le_mul ht q.prod (mul_nonneg hv q.front) (by linarith only [hx,hy])
  have h₃ : y^2 ≤ (x+38)*y := by
    linarith only [mul_le_mul_of_nonneg_right hx hy,hy]
  have h₄ := mul_le_mul_of_nonneg_left h₃ (by linarith only [hx,hy] : 0 ≤ x+38)
  have h₅ : 14175 ≤ (x+38)^2*y := by
    have hh : (45:ℚ) ≤ x+38 := by linarith only [q.low,hx]
    have he : (45:ℚ)^2 ≤ (x+38)^2 := sq_le_sq' (by linarith only [hh]) hh
    exact (show (14175:ℚ) ≤ 45^2*7 by norm_num).trans
      (mul_le_mul he q.low (by norm_num) (sq_nonneg _))
  norm_num [val,Certificate.rat,unit,Census.p,Census.scale] at h ⊢
  linarith only [h,hp,h₂,h₄,h₅]
theorem AxisRoom.medium (q : AxisRoom v i y) (hb : b ≤ 183/100*i)
    (h : n*Census.scale ≤ 64*v*Census.p*(2/θ*i+b*v)+3500000000000) (hx : y ≤ x) :
    n ≤ val 157*(x+38)^2*y := by
  apply axis_heavy q hx h
  have hv : 0 ≤ v := by linarith only [q.one]
  rw [θ]
  linarith only [q.front,mul_le_mul_of_nonneg_right q.one q.front,mul_le_mul_of_nonneg_right hb hv, mul_nonneg hv q.front]
theorem AxisRoom.large (q : AxisRoom v i y) (hb : b ≤ 183/100*i)
    (h : n*Census.scale ≤ 34*v*Census.p*((v+1)/θ*i+b*v)+3500000000000) (hx : y ≤ x) :
    n ≤ val 157*(x+38)^2*y := by
  apply axis_heavy q hx h
  have hv : 0 ≤ v := by linarith only [q.one]
  rw [θ]
  linarith only [q.front,mul_le_mul_of_nonneg_right hb hv, mul_nonneg hv q.front]
end Iris71.Geo
end
end

/- AtlasAxisResult71 -/
section
set_option maxHeartbeats 1320000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
theorem Host.axis_strong (q : Host c E P true z g s t Γ h I D sh cv)
    {f : Family} (hf : f = .front ∨ f = .full) (ht : Classified f P) (hc : 157 ≤ c.curve)
    (hm : ∀ x ≥ z.H, z.N ≤ val 157*(x+38)^2*z.H) :
    Outcome c A₀ P z := by
  refine ⟨f,ht,.small (.proper hf ?_) (q.refresh f).plain⟩
  intro x _ hx
  have hx' : z.H ≤ x := by rcases hf with rfl|rfl <;> exact hx
  exact (hm x hx').trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (val_le.mpr hc) (sq_nonneg _)) q.charged.height)
theorem Host.axis_base (q : Host c E P true z g s t Γ h I D sh cv)
    (hc : (c = Dual.first ∧ E = E₁) ∨ (c = Dual.second ∧ E = E₂))
    (b : AxisBounds P F) (h' : AxisRoom (degreeG P) (degreeI P) z.H)
    (hb : planeB F ≤ 18)
    (h : z.N*Census.scale ≤ 105*degreeG P*Census.p*(2/θ*degreeI P+planeB F*degreeG P)+3500000000000) :
    Outcome c A₀ P z := by
  have hb' : (planeB F:ℚ) ≤ 18 := by exact_mod_cast hb
  rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · apply q.small_flexible (n:=8400) (by decide)
    have h₀ := q.axisI
    have h₁ := q.charged.front
    rw [Entry.I,Dual.B,q.axisG,E₁] at h₀
    rw [q.axisG,E₁] at h₁
    exact axis_base_a h' (by linarith only [h₁,b.one])
      (by linarith only [h₀,h₁,b.one,b.front]) hb' h
  exact q.small_flexible (n:=12700) (by decide) (axis_base_b h' hb' h)
theorem Host.axis_mild (q : Host c E P true z g s t Γ h I D sh cv)
    (hc : (c = Dual.first ∧ E = E₁) ∨ (c = Dual.second ∧ E = E₂)) (he : 1496/100 ≤ E)
    (b : AxisBounds P F) (p : PlaneLaw P F d)
    (hy : planeY F = 1) (hx : planeX F ≤ 5) (hn : ParentProbe P F) : Outcome c A₀ P z := by
  have hr := axis_read_low q.parent p hx hy
  have h₁ := q.axis_room he b
  have h₂ : θ*(planeX F:ℚ) ≤ 2 := by
    rw [θ]
    linarith only [show (planeX F:ℚ) ≤ 5 by exact_mod_cast hx]
  have h₃ : (planeY F:ℚ)+1 ≤ 2 := by norm_num [hy]
  have h₄ : 2/θ ≤ 90 := by norm_num [θ]
  by_cases hb : planeB F ≤ 18
  · exact q.axis_base hc b h₁ hb
      (q.axis_sum p hy.ge hn b hr (axis_rate_low b.one b.width) h₂ h₃ h₄)
  have hx' : 1 ≤ planeX F := hy.ge.trans p.xy
  have ht := p.front hy.ge (.inl ⟨hx',by omega⟩)
  have hl := q.charged.front
  rw [q.axisG] at hl
  have hg : degreeG P ≤ 93 := by
    linarith only [mul_le_mul_of_nonneg_right he (degreeG_nn q.parent), hl, q.grades.front ht]
  have h₅ := q.axis_sum p hy.ge hn b hr (axis_rate_front b.one hg) h₂ h₃ h₄
  exact q.axis_strong (.inl rfl) ht (by rcases hc with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide)
    (fun _ h => h₁.medium b.seedB h₅ h)
end Iris71.Geo
end
end

/- AtlasAxisProper71 -/
section
set_option maxHeartbeats 1320000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
theorem Host.axis_proper (q : Host c E P true z g s t Γ h I D sh cv)
    (_hd : z.N*Census.scale+debit z ≤ Γ.card) (_he : 14 ≤ E)
    (hc : (c = Dual.first ∧ E = E₁) ∨ (c = Dual.second ∧ E = E₂))
    (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d)
    (hy : 1 ≤ planeY F) (hn : ParentProbe P F) : Outcome c A₀ P z := by
  have he : 1496/100 ≤ E := by
    rcases hc with ⟨_,rfl⟩|⟨_,rfl⟩ <;> norm_num [E₁,E₂]
  have b := q.axis_bounds he hv p hy
  by_cases hh : 2 ≤ planeY F ∨ 6 ≤ planeX F
  · have ht := p.full (hh.imp_right (fun hx => Or.inl ⟨hy,hx⟩))
    have h₀ := (q.grades.full ht).1
    rw [q.axisG] at h₀
    have hg : degreeG P ≤ 28 := by
      linarith only [h₀,mul_le_mul_of_nonneg_right he (degreeG_nn q.parent)]
    have hf := p.fee_le q.parent.size
    have h₁ := (Dual.slope.le_fee (by exact_mod_cast p.xy)).trans hf
    have hx : θ*(planeX F:ℚ) ≤ degreeG P+1 := by
      unfold Plane.fee at hf
      linarith only [hf,mul_nonneg (sub_nonneg.mpr Dual.slope.lt.le) (Nat.cast_nonneg (α:=ℚ) (planeY F))]
    have hk : (degreeG P+1)/θ ≤ 90 := by rw [θ];linarith only [hg]
    have h₂ := q.axis_sum p hy hn b (axis_read_high q.parent p hy hh) (axis_rate_full b.one hg)
      hx (add_le_add h₁ le_rfl) hk
    exact q.axis_strong (.inr rfl) ht (by rcases hc with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide)
      (fun _ h => (q.axis_room he b).large b.seedB h₂ h)
  exact q.axis_mild hc he b p (by omega) (by omega) hn
end Iris71.Geo
end
end

/- QuartzAxis -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
abbrev Spot (e : ℕ) := Fin 5 × Fin (e+1)
variable {e : ℕ}
section Algebra
variable {R : Type} [CommRing R]
def jets (u v : R) : Fin 5 → R := ![1,u,u^2,v,u*v]
def entry (e : ℕ) (u v z : R) (i : Spot e) := z^(i.2 : ℕ) * jets u v i.1
def coef (P : Spot e → R) (z : R) (i : Fin 5) := ∑ k : Fin (e+1), P (i,k) * z^(k:ℕ)
def value5 (P : Spot e → R) (u v z : R) :=
  coef P z 0 + coef P z 1 * u + coef P z 2 * u^2 + coef P z 3 * v + coef P z 4 * (u*v)
theorem entry_eq (P : Spot e → R) (u v z : R) :
    ∑ i, P i * entry e u v z i = value5 P u v z := by
  rw [Fintype.sum_prod_type]
  have h (i : Fin 5) :
      (∑ k, P (i,k) * entry e u v z (i,k)) = coef P z i * jets u v i := by
    simp only [entry,coef,sum_mul,mul_assoc]
  simp_rw [h]
  rw [Fin.sum_univ_five]
  change coef P z 0 * 1 + _ + _ + _ + _ = _
  rw [mul_one]
  rfl
theorem entry_map {S : Type} [CommRing S] (j : R →+* S) (u v z : R) (i : Spot e) :
    j (entry e u v z i) = entry e (j u) (j v) (j z) i := by
  have h (a : Fin 5) : j (jets u v a) = jets (j u) (j v) a := by
    fin_cases a <;> simp [jets]
  rw [entry,entry,map_mul,map_pow,h]
def center (P : Spot e → R) (y : R) (i : Spot e) :=
  ![P (0,i.2) + P (1,i.2)*y + P (2,i.2)*y^2,
    P (1,i.2) + 2*P (2,i.2)*y, P (2,i.2), P (3,i.2) + P (4,i.2)*y,P (4,i.2)] i.1
theorem center_ne {P : Spot e → R} (hn : P ≠ 0) (y : R) : center P y ≠ 0 := by
  intro hz
  apply hn
  funext i
  obtain ⟨a,k⟩ := i
  have h₂ : P (2,k) = 0 := congrFun hz (2,k)
  have h₄ : P (4,k) = 0 := congrFun hz (4,k)
  have h₁ : P (1,k) + 2*P (2,k)*y = 0 := congrFun hz (1,k)
  have h₃ : P (3,k) + P (4,k)*y = 0 := congrFun hz (3,k)
  simp only [h₂,h₄,mul_zero,zero_mul,add_zero] at h₁ h₃
  have h₀ : P (0,k) + P (1,k)*y + P (2,k)*y^2 = 0 := congrFun hz (0,k)
  simp only [h₁,h₂,zero_mul,add_zero] at h₀
  fin_cases a
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄
theorem center_eq (P : Spot e → R) (y u v z : R) :
    value5 (center P y) (u-y) v z = value5 P u v z := by
  have h₀ : coef (center P y) z 0 = coef P z 0 + coef P z 1*y + coef P z 2*y^2 := by
    simp only [coef,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    change (P (0,i) + P (1,i)*y + P (2,i)*y^2) * z^(i:ℕ) = _
    ring
  have h₁ : coef (center P y) z 1 = coef P z 1 + 2*coef P z 2*y := by
    simp only [coef,mul_sum,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    change (P (1,i) + 2*P (2,i)*y) * z^(i:ℕ) = _
    ring
  have h₃ : coef (center P y) z 3 = coef P z 3 + coef P z 4*y := by
    simp only [coef,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    change (P (3,i) + P (4,i)*y) * z^(i:ℕ) = _
    ring
  have h₂ : coef (center P y) z 2 = coef P z 2 := rfl
  have h₄ : coef (center P y) z 4 = coef P z 4 := rfl
  rw [value5,value5,h₀,h₁,h₂,h₃,h₄]
  ring
end Algebra
theorem produce_primitive {κ : Type} (x y : L)
    (f : κ → Polynomial L) (a : κ → L) (P : Spot e → XField)
    (hn : P ≠ 0) (h : ∀ z, value5 P
      (algebraMap (Polynomial L) XField (f z))
      (algebraMap (Polynomial L) XField (f z).derivative) (RatFunc.C (a z)) = 0) :
    ∃ Q : Spot e → Polynomial L, (∃ i, (Q i).eval x ≠ 0) ∧
    ∀ z, value5 Q (f z - Polynomial.C y) (f z).derivative (Polynomial.C (a z)) = 0 := by
  let M (z : κ) := entry e (f z - Polynomial.C y) (f z).derivative (Polynomial.C (a z))
  let P' := center P (RatFunc.C y)
  have hv (z : κ) : ∑ j, P' j * algebraMap (Polynomial L) XField (M z j) = 0 := by
    simp only [M,P',entry_map,map_sub,RatFunc.algebraMap_C]
    rw [entry_eq,center_eq]
    exact h z
  obtain ⟨Q,hQ,hw⟩ := normalize M x P' (center_ne hn _) hv
  refine ⟨Q,hQ,fun z => ?_⟩
  rw [← entry_eq]
  exact hw z
end Sheet
end Quartz71
end
end

/- QuartzCast -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
def jetsPair : Fin 5 → ℕ × ℕ := ![(0,0),(1,0),(2,0),(0,1),(1,1)]
def jetsSmall : Finset (ℕ × ℕ) := {(0,0),(1,0),(2,0),(0,1),(1,1)}
variable {e : ℕ} {H : Law}
theorem jetsSmall_index (hx : jetDegree H ≤ 2) (hv : degreeOf 1 H ≤ 1) :
    ∀ d ∈ H.support, jetIndex d ∈ jetsSmall := by
  intro d hd
  have h₀ := (jet_index hd).trans hx
  have h₁ := (le_degreeOf_of_mem_support 1 hd).trans hv
  simp only [jetsSmall,jetIndex,mem_insert,mem_singleton,Prod.mk.injEq]
  omega
theorem jetsSmall_exists (d : ℕ × ℕ) (hd : d ∈ jetsSmall) : ∃ i : Fin 5, jetsPair i = d := by
  simp only [jetsSmall,mem_insert,mem_singleton] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩
  · exact ⟨4,rfl⟩
def entries (e : ℕ) (H : Law) (j : Spot e) :=
  (slice H (jetsPair j.1).1 (jetsPair j.1).2).coeff j.2
theorem entries_ne (hn : H ≠ 0) (hm : degreeOf 2 H < p) (he : seedDegree H ≤ e)
    (hx : jetDegree H ≤ 2) (hv : degreeOf 1 H ≤ 1) : entries e H ≠ 0 := by
  intro hz
  obtain ⟨d,hd⟩ := support_nonempty.mpr hn
  obtain ⟨i,hi⟩ := jetsSmall_exists _ (jetsSmall_index hx hv d hd)
  have hh := slice_ne hm hd
  let P := slice H (d 0) (d 1)
  have ht : P.natDegree < e+1 := Nat.lt_succ_of_le ((slice_degree ..).trans he)
  apply Polynomial.leadingCoeff_ne_zero.mpr hh
  have hv' : entries e H (i,⟨P.natDegree,ht⟩) = 0 := congrFun hz _
  simp only [entries,hi,jetIndex] at hv'
  exact hv'
theorem entries_coef (he : seedDegree H ≤ e) (i : Fin 5) (z : K) :
    coef (entries e H) (seed z) i = atom H (jetsPair i).1 (jetsPair i).2 z := by
  rw [atom,Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le ((slice_degree ..).trans he)),
    ← Fin.sum_univ_eq_sum_range]
  rfl
theorem entries_eval (he : seedDegree H ≤ e) (hx : jetDegree H ≤ 2) (hv : degreeOf 1 H ≤ 1)
    (u v : XField) (z : K) : value5 (entries e H) u v (seed z) =
    eval ![u,v,seed z,seed (σ z)] H := by
  rw [value5,eval_slices _ (jetsSmall_index hx hv)]
  simp only [entries_coef he,jetsSmall,sum_insert (by decide : (0,0) ∉
    ({(1,0),(2,0),(0,1),(1,1)} : Finset (ℕ × ℕ))),
    sum_insert (by decide : (1,0) ∉ ({(2,0),(0,1),(1,1)} : Finset (ℕ × ℕ))),
    sum_insert (by decide : (2,0) ∉ ({(0,1),(1,1)} : Finset (ℕ × ℕ))),
    sum_insert (by decide : (0,1) ∉ ({(1,1)} : Finset (ℕ × ℕ))),sum_singleton]
  change atom H 0 0 z + atom H 1 0 z * u + atom H 2 0 z * u^2 +
    atom H 0 1 z * v + atom H 1 1 z * (u*v) = _
  unfold atom
  ring
theorem entries_apply (he : seedDegree H ≤ e) (hx : jetDegree H ≤ 2) (hv : degreeOf 1 H ≤ 1)
    {g : Decoders} {z : K} (hz : eval (point g z) H = 0) :
    value5 (entries e H) (algebraMap (Polynomial L) XField (liftPoly (g z)))
      (algebraMap (Polynomial L) XField (liftPoly (g z)).derivative)
      (RatFunc.C (algebraMap K L z)) = 0 := by
  change value5 (entries e H) _ _ (seed z) = 0
  have hh : (liftPoly (g z)).derivative = liftPoly (g z).derivative := Polynomial.derivative_map ..
  rw [entries_eval he hx hv,hh]
  exact hz
end Sheet
end Quartz71
end
end

/- QuartzLocal -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {e : ℕ}
def sp (Q : Spot e → Polynomial L) (x : L) (i : Fin 5) : Vec e :=
  fun k => (Q (i,k)).eval x
def spD (Q : Spot e → Polynomial L) (x : L) (i : Fin 5) : Vec e :=
  fun k => (Q (i,k)).derivative.eval x
theorem coef_sp (Q : Spot e → Polynomial L) (x z : L) (i : Fin 5) :
    (coef Q (Polynomial.C z) i).eval x = atZ (sp Q x i) z := by
  rw [coef,Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,atZ,sp]
theorem coef_spD (Q : Spot e → Polynomial L) (x z : L) (i : Fin 5) :
    (coef Q (Polynomial.C z) i).derivative.eval x = atZ (spD Q x i) z := by
  rw [coef,Polynomial.derivative_sum,Polynomial.eval_finsetSum]
  refine sum_congr rfl fun j _ => ?_
  rw [← map_pow,Polynomial.derivative_mul,Polynomial.derivative_C,mul_zero,add_zero,
    Polynomial.eval_mul,Polynomial.eval_C]
  rfl
variable {Q : Spot e → Polynomial L} {f : Polynomial L} {x y z : L}
theorem hit₀ (hh : f.eval x = y)
    (he : value5 Q (f - Polynomial.C y) f.derivative (Polynomial.C z) = 0) :
    form (b := 2) ![sp Q x 0,sp Q x 3,0] (f.derivative.eval x) z = 0 := by
  have ha : (value5 Q (f - Polynomial.C y) f.derivative (Polynomial.C z)).eval x = 0 := by
    rw [he,Polynomial.eval_zero]
  rw [form2,atZ_zero,zero_mul,add_zero]
  simpa only [value5,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_pow,
    Polynomial.eval_C,hh,sub_self,mul_zero,zero_mul,add_zero,zero_pow (by decide : 2 ≠ 0),
    coef_sp] using ha
theorem hit₁ (hh : f.eval x = y) (hd : sp Q x 3 = 0)
    (he : value5 Q (f - Polynomial.C y) f.derivative (Polynomial.C z) = 0) :
    form (b := 2) ![spD Q x 0,sp Q x 1 + spD Q x 3,sp Q x 4] (f.derivative.eval x) z = 0 := by
  have ha : (value5 Q (f - Polynomial.C y) f.derivative (Polynomial.C z)).derivative.eval x = 0 := by
    rw [he,map_zero,Polynomial.eval_zero]
  rw [form2,atZ_add]
  simp only [value5,pow_two,map_add,Polynomial.derivative_mul,map_sub,Polynomial.derivative_C,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_C,
    hh,sub_self,sub_zero,mul_zero,zero_mul,add_zero,zero_add,coef_spD,coef_sp,hd,atZ_zero] at ha
  linear_combination ha
theorem miss₀ (hh : f.eval x ≠ y) (ha : sp Q x 0 = 0) (hd : sp Q x 3 = 0)
    (hr : sp Q x 4 = 0)
    (he : value5 Q (f - Polynomial.C y) f.derivative (Polynomial.C z) = 0) :
    form (b := 1) ![sp Q x 1 - y • sp Q x 2,sp Q x 2] (f.eval x) z = 0 := by
  have hv : (value5 Q (f - Polynomial.C y) f.derivative (Polynomial.C z)).eval x = 0 := by
    rw [he,Polynomial.eval_zero]
  simp only [value5,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_pow,
    Polynomial.eval_C,coef_sp,ha,hd,hr,atZ_zero,zero_mul,zero_add,add_zero] at hv
  rw [form1,atZ_sub,atZ_smul]
  apply (mul_eq_zero.mp (show (f.eval x-y)*(atZ (sp Q x 1) z - y*atZ (sp Q x 2) z +
    atZ (sp Q x 2) z * f.eval x) = 0 from ?_)).resolve_left (sub_ne_zero.mpr hh)
  linear_combination hv
end Sheet
end Quartz71
end
end

/- QuartzChoose -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {e : ℕ} {κ : Type}
def Allowed (f : κ → Polynomial L) (a : κ → L) (x y : L) (e : ℕ) : Prop :=
  ∃ A : Station 2 1 e, A.x = x ∧ A.y = y ∧ ∀ z, A.covers (f z) (a z)
variable {f : κ → Polynomial L} {a : κ → L} {x y : L}
theorem of_slope {P : Mat 2 e} (hn : P ≠ 0)
    (hh : ∀ z, (f z).eval x = y → form P ((f z).derivative.eval x) (a z) = 0) :
    Allowed f a x y e := by
  refine ⟨⟨x,y,true,poly P,poly_ne hn,(poly_deg P).1,(poly_deg P).2⟩,rfl,rfl,?_⟩
  intro z hz
  change eval ![(f z).derivative.eval x,a z] (poly P) = 0
  rw [poly_eval]
  exact hh z hz
theorem of_value {P : Mat 1 e} (hn : P ≠ 0)
    (hh : ∀ z, (f z).eval x ≠ y → form P ((f z).eval x) (a z) = 0) :
    Allowed f a x y e := by
  refine ⟨⟨x,y,false,poly P,poly_ne hn,(poly_deg P).1,(poly_deg P).2⟩,rfl,rfl,?_⟩
  intro z hz
  change eval ![(f z).eval x,a z] (poly P) = 0
  rw [poly_eval]
  exact hh z hz
theorem allowed_of_primitive {Q : Spot e → Polynomial L}
    (hn : ∃ i, (Q i).eval x ≠ 0)
    (hq : ∀ z, value5 Q (f z - Polynomial.C y) (f z).derivative (Polynomial.C (a z)) = 0) :
    Allowed f a x y e := by
  by_contra hall
  have h₀ : (![sp Q x 0,sp Q x 3,0] : Mat 2 e) = 0 := by
    by_contra hn'
    exact hall (of_slope hn' fun z hz => hit₀ hz (hq z))
  have ha : sp Q x 0 = 0 := congrFun h₀ 0
  have hd : sp Q x 3 = 0 := congrFun h₀ 1
  have h₁ : (![spD Q x 0,sp Q x 1 + spD Q x 3,sp Q x 4] : Mat 2 e) = 0 := by
    by_contra hn'
    exact hall (of_slope hn' fun z hz => hit₁ hz hd (hq z))
  have hr : sp Q x 4 = 0 := congrFun h₁ 2
  have h₂ : (![sp Q x 1 - y • sp Q x 2,sp Q x 2] : Mat 1 e) = 0 := by
    by_contra hn'
    exact hall (of_value hn' fun z hz => miss₀ hz ha hd hr (hq z))
  have hc : sp Q x 2 = 0 := congrFun h₂ 1
  have hb : sp Q x 1 - y • sp Q x 2 = 0 := congrFun h₂ 0
  rw [hc,smul_zero,sub_zero] at hb
  obtain ⟨⟨i,j⟩,hh⟩ := hn
  apply hh
  fin_cases i
  · exact congrFun ha j
  · exact congrFun hb j
  · exact congrFun hc j
  · exact congrFun hd j
  · exact congrFun hr j
theorem allowed_of_value5 {P : Spot e → XField} (hn : P ≠ 0)
    (hp : ∀ z, value5 P (algebraMap (Polynomial L) XField (f z))
      (algebraMap (Polynomial L) XField (f z).derivative) (RatFunc.C (a z)) = 0)
    (x y : L) : Allowed f a x y e := by
  obtain ⟨Q,hu,hw⟩ := produce_primitive x y f a P hn hp
  exact allowed_of_primitive hu hw
end Sheet
end Quartz71
end
end

/- QuartzQuadratic -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
open Sheet
theorem Input.quadratic (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    {H : Law} (hn : H ≠ 0) (hv : degreeOf 1 H ≤ 1)
    (hm : degreeOf 2 H < p) (hx : jetDegree H ≤ 2)
    (hc : Counts g Γ H) : Γ.card ≤ 4009 * seedDegree H + 23 := by
  let f (z : Γ) := liftPoly (g z)
  let l (z : Γ) := algebraMap K L z
  have ht (i : I) : Allowed f l (anchor i) (symbol r i) (seedDegree H) := by
    exact allowed_of_value5 (f := f) (a := l) (entries_ne hn hm le_rfl hx hv)
      (fun z => entries_apply le_rfl hx hv (hc z z.property)) _ _
  unfold Allowed at ht
  choose A hx hy hw using ht
  exact h.station_count hΓ A hx hy fun z hz i => hw i ⟨z,hz⟩
theorem Input.quadratic_direct (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    {H : Law} {N : ℕ} (hir : Irreducible H) (hv : degreeOf 1 H = 1)
    (hx : jetDegree H ≤ 2)
    (hf : Fee (jetDegree H) (degreeOf 2 H) (degreeOf 3 H) N)
    (hc : Counts g Γ H) : Γ.card ≤ N := by
  have caps : degreeOf 2 H ≤ 750 ∧ degreeOf 3 H ≤ 30 ∧ 397*10^12 ≤ N := by
    generalize jetDegree H = x at hx hf
    generalize degreeOf 2 H = b at hf ⊢
    generalize degreeOf 3 H = c at hf ⊢
    cases hf <;> omega
  have hc' := h.quadratic hΓ hir.ne_zero hv.le (caps.1.trans_lt (by decide)) hx hc
  unfold seedDegree Soft.Twist.p at hc'
  omega
end Quartz71
end
end

/- IrisAxisCubic -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
theorem Host.axis_cubic (q : Host c E P true z g s t Γ h I D sh cv)
    (he : 1496/100 ≤ E) (hv : dim (planeIdeal P) = 3)
    (p : PlaneLaw P F d) (l : InGraph P F H) (hy : planeY F = 1)
    (hx : planeX F ≤ 3) : Outcome c A₀ P z := by
  have b := q.axis_bounds he hv p hy.ge
  have ha : planeA F ≤ 11800 := by exact_mod_cast b.seedA
  have hb := b.seedB
  have hi := q.axisI
  rw [Entry.I,Dual.B] at hi
  have hi' := mul_le_mul_of_nonneg_right he b.front
  have hg := q.axisG
  have hg' := mul_le_mul_of_nonneg_right he (degreeG_nn q.parent)
  obtain ⟨G,j⟩ := Slope.represent l.lift l.proportional p q.labels
  obtain ⟨_,_,_,_,_,u,_⟩ := q.packet.input q.tuning.low q.tuning.high
  have hn := q.number
  have ha' := j.first.trans_lt (ha.trans_lt (show 11800 < p7000 by decide))
  apply q.small_front
  norm_num [val,unit,Certificate.rat,Census.scale] at hn ⊢
  by_cases h₂ : planeX F ≤ 2
  · have hh := u.quadratic q.sample j.irred.ne_zero ((j.slope.trans hy).le)
      ha' (j.width.trans_le h₂) j.samples
    unfold Quartz71.seedDegree Soft.Twist.p at hh
    rw [j.first,j.second] at hh
    have hv' := Nat.cast_le (α:=ℚ) |>.mpr hh
    push_cast at hv'
    have ha'' := b.seedA
    linarith only [hi,hg,hi',hg',hn,hb,b.one,hv',ha'',b.front]
  have h₃ : planeX F = 3 := by omega
  have hu := p.fee_le q.parent.size
  rw [hy,h₃,Plane.fee,θ] at hu
  norm_num at hu
  have hm : 42614129160 ≤ p7000*max (planeB F) 20+400010 :=
    (show 42614129160 ≤ p7000*20+400010 by decide).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (le_max_right ..)) _)
  have hh := u.general_cubic q.sample hm j.irred.ne_zero ha' (j.width.trans_le hx)
    (j.slope.trans hy).le (by
      unfold Quartz71.seedDegree Soft.Twist.p p7000
      rw [j.first,j.second];omega) j.samples
  have hv' := Nat.cast_le (α:=ℚ) |>.mpr hh
  unfold p7000 at hv'
  push_cast at hv'
  rcases le_total (planeB F:ℚ) 20 with hl|hl
  · rw [max_eq_right hl] at hv'
    linarith only [hi,hg,hi',hg',hn,b.front,hv',hu]
  rw [max_eq_left hl] at hv'
  linarith only [hi,hg,hi',hg',hn,hb,b.one,hv',b.front]
end Iris71.Geo
end
end

/- IrisAxisClip -/
section
set_option maxHeartbeats 1250000
namespace Iris71.Dual
open Finset Census
variable {P : Phase} {C : Sheet} {z : Entry} {E r x f d : ℚ}
variable {ι κ : Type*} {I : Finset ι} {J : Finset κ} {s : ι → Sheet} {l : κ → Curve}
def Sheet.clip (C : Sheet) (h : 0 ≤ z.N) : Sheet :=
  ⟨min C.N z.N,C.n,C.H,le_min C.samples h,C.degree,C.height⟩
theorem Sheet.Span.clip (hc : C.Span P d) (h : 0 ≤ z.N) : (C.clip h).Span P d :=
  (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (min_le_left C.N z.N) (reciprocal_nn _)) scale_pos.le).trans hc
theorem Allocation.clip (a : Allocation P E z I J s l) (h : 0 ≤ z.N) :
    Allocation P E z I J (fun i => (s i).clip h) l := by
  refine ⟨fun i hi ht => Sheet.Span.clip (a.cart i hi ht) h,a.curve,?_,a.charge⟩
  intro ht
  by_cases hb : ∀ i ∈ I, (s i).N ≤ z.N
  · apply (a.samples ht).trans
    apply add_le_add_left
    exact Finset.sum_le_sum (fun i hi => le_min le_rfl (hb i hi))
  push Not at hb
  obtain ⟨i,hi,hb⟩ := hb
  refine le_trans ?_ (le_add_of_nonneg_right (Finset.sum_nonneg (fun j _ => (l j).samples)))
  exact (show z.N ≤ ((s i).clip h).N from le_min hb.le le_rfl).trans
    (Finset.single_le_sum (fun j _ => ((s j).clip h).samples) hi)
theorem Allocation.axis_parent (a : Allocation P E z I J s l)
    (hf : Frame P E) (hp : P.Tangent) (h : 0 ≤ z.N)
    (hx : 0 ≤ x) (hb : x*z.N ≤ B*f)
    (hs : ∀ i ∈ I, ∀ r, Active z r → (s i).Axis P r f) :
    P.AxisPaid z x := by
  apply (a.clip h).axis hf hp (fun i _ =>
    (mul_le_mul_of_nonneg_left (min_le_right (s i).N z.N) hx).trans hb)
  intro i hi r hr
  obtain ⟨d,hd,hc,hn,he⟩ := (hs i hi r hr).span
  exact ⟨d,hd,hc,hn,he.clip h⟩
end Iris71.Dual
end

/- IrisAxisPayment -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
theorem Host.axis_paid (q : Host c E P true z g s t Γ h I D sh cv)
    (p : PlaneLaw P F d) (hy : 1 ≤ planeY F) (ht : c.Tangent)
    {x f : ℚ} (hx : 0 ≤ x) (hf : f = Plane.fee θ (planeX F) (planeY F))
    (h₆ : f ≤ 6) (hb : x*z.N ≤ B*f) : c.AxisPaid z x := by
  apply q.alloc.axis_parent q.frame ht q.charged.samples hx hb
  intro i hi r hr
  obtain ⟨J,Γ',s',a,he,hl,_⟩ := q.panels i hi hr.1
  have hs := q.alloc.cart i hi hr.1
  rw [he] at hs ⊢
  have hje := projected_dimension a.prime a.size a.seeds true
  exact (a.reads p.prime (hl p.mem) p.free hy).axis q.frame hs hr
    (by exact_mod_cast p.xy) (by exact_mod_cast hy) (surfaceN_nn hje.le)
    (projected_N a.prime a.size a.seeds true) hf h₆
end Iris71.Geo
end
end

/- QuartzTinyLinear -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
def TinyLinear : Prop :=
  ∀ {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {H : Raw}
    {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ}
    {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve},
    Host c E P true z g s t Γ h I D sh cv →
    ((c = Dual.first ∧ E = E₁) ∨ (c = Dual.second ∧ E = E₂)) →
    dim (planeIdeal P) = 3 → PlaneLaw P F 1 → InGraph P F H →
    1 ≤ planeA F → 1 ≤ planeB F → planeA F ≤ 11000 → planeB F ≤ 2000 →
    0 < tinyFee (planeX F) (planeY F) →
    Γ.card ≤ (if planeY F = 2 then 14000 else 400000) * (2130706433*planeB F+30100)
end Iris71.Geo.Radial
end
end

/- AtlasRelaySeeds71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
namespace Radial
open MvPolynomial
theorem seed_positive (p : PlaneLaw P F d) (v : InGraph P F H) (l : TwoLight P)
    (hy : 1 ≤ planeY F) : 1 ≤ planeA F ∧ 1 ≤ planeB F := by
  obtain ⟨G,u⟩ := make_law p v hy
  have hn : tangent F (jetH H) ∉ P := axis_det l v
  have h₃ : degreeOf 3 (jetH H) ≤ planeA F := by
    rw [u.shift]
    refine (degreeOf_add_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_) ?_)
    · rw [degreeOf_X_of_ne (by decide : (3:Fin 5) ≠ 2),add_zero]
      exact degreeOf_le_iff.mpr fun e he => (u.balance.bottom _ he).2.2.1
    exact degreeOf_le_iff.mpr fun e he => (u.balance.top _ he).2.2.1
  have h₄ : degreeOf 4 (jetH H) ≤ planeB F := by
    rw [u.shift]
    refine (degreeOf_add_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_) ?_)
    · rw [degreeOf_X_of_ne (by decide : (4:Fin 5) ≠ 2),add_zero]
      exact degreeOf_le_iff.mpr fun e he => (u.balance.bottom _ he).2.2.2
    exact degreeOf_le_iff.mpr fun e he => (u.balance.top _ he).2.2.2
  rw [tangent_apply] at hn
  constructor
  · by_contra! ha
    apply hn
    rw [pderiv_eq_zero_of_degreeOf_eq_zero (show degreeOf 3 F = 0 from Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ha)),
      pderiv_eq_zero_of_degreeOf_eq_zero (show degreeOf 3 (jetH H) = 0 by omega),
      zero_mul,mul_zero,sub_zero]
    exact P.zero_mem
  by_contra! hb
  apply hn
  rw [pderiv_eq_zero_of_degreeOf_eq_zero (show degreeOf 4 F = 0 from Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hb)),
    pderiv_eq_zero_of_degreeOf_eq_zero (show degreeOf 4 (jetH H) = 0 by omega),
    zero_mul,mul_zero,sub_zero]
  exact P.zero_mem
end Radial
theorem Host.vote_caps (q : Host c E P true z g s t Γ h I D sh cv)
    (he : 1496/100 ≤ E) (hv : dim (planeIdeal P) = 3)
    (p : PlaneLaw P F 1) (hy : 1 ≤ planeY F) :
    planeA F ≤ 11000 ∧ planeB F ≤ 2000 := by
  have b := q.axis_bounds he hv p hy
  constructor
  · by_cases h₀ : 500 ≤ planeA F
    · have hj := q.axisJ
      rw [Entry.R,Dual.A] at hj
      have hu := p.lowerJ q.parent.prime q.parent.size hv
      norm_num [θ] at hu
      have ht : (planeA F:ℚ) ≤ 11000 := by
        linarith only [q.grades.back (p.back h₀),q.charged.degree,hj,hu,
          mul_le_mul_of_nonneg_right he b.reverse]
      exact_mod_cast ht
    omega
  by_cases h₀ : 17 ≤ planeB F
  · have hi := q.axisI
    rw [Entry.I,Dual.B] at hi
    have hf := p.front hy (.inl ⟨hy.trans p.xy,h₀⟩)
    have ht : (planeB F:ℚ) ≤ 2000 := by
      linarith only [q.grades.front hf,q.charged.degree,hi,b.seedB,
        mul_le_mul_of_nonneg_right he b.front]
    exact_mod_cast ht
  omega
end Iris71.Geo
end
end

/- AtlasRelayClass71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
theorem PlaneLaw.family_vote (p : PlaneLaw P F d) (hy : 1 ≤ planeY F)
    (hx : planeY F ≤ 2 → 4 ≤ planeX F) (hb : 1 ≤ planeB F) :
    Classified (Radial.family (planeX F) (planeY F) (planeB F)) P := by
  unfold Radial.family
  split
  · rename_i hh
    rcases hh with hl|hl
    · exact p.full (.inl hl)
    exact p.full (.inr (.inl ⟨hy,hl⟩))
  rename_i hh
  split
  · rename_i hh'
    exact p.weak hy hh'.ge hb
  split
  · rename_i h₀
    exact p.front hy (.inr (.inr (.inr ⟨hx (by omega),h₀⟩)))
  exact .inl rfl
theorem Host.vote_floors (q : Host c E P true z g s t Γ h I D sh cv)
    (he : 0 ≤ E) (hv : dim (planeIdeal P) = 3)
    (p : PlaneLaw P F 1) :
    Radial.floorG E (planeX F) (planeY F) ≤ z.G ∧
    Radial.floorH E (planeX F) (planeY F) (planeB F) ≤ z.H ∧
    Radial.floorJ E (planeX F) (planeY F) (planeA F) ≤ z.J := by
  have hG : Radial.floorG E (planeX F) (planeY F) ≤ z.G := by
    rw [q.axisG]
    exact mul_le_mul_of_nonneg_left (p.fee_le q.parent.size) he
  refine ⟨hG,?_,?_⟩
  · have hi := mul_le_mul_of_nonneg_left (p.lowerI q.parent.prime q.parent.size hv) he
    rw [← q.axisI,Entry.I] at hi
    norm_num [Dual.B] at hi
    rw [Radial.floorH,add_comm,←le_sub_iff_add_le,div_le_iff₀ (mul_pos (by norm_num) Dual.B_pos)]
    unfold Plane.a Dual.B
    linarith only [hG,hi]
  have hj := mul_le_mul_of_nonneg_left (p.lowerJ q.parent.prime q.parent.size hv) he
  rw [← q.axisJ,Entry.R] at hj
  norm_num [Dual.A] at hj
  rw [Radial.floorJ,add_comm,←le_sub_iff_add_le,div_le_iff₀ (mul_pos (by norm_num) Dual.A_pos)]
  unfold Plane.a Dual.A
  linarith only [hG,hj]
end Iris71.Geo
end
end

/- AtlasRelayPaid71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
theorem Host.vote_apply (q : Host c E P true z g s t Γ h I D sh cv)
    (he : 0 ≤ E) (ht : c.Tangent) (hv : dim (planeIdeal P) = 3)
    (p : PlaneLaw P F 1) (hy : 1 ≤ planeY F)
    (hx : planeY F ≤ 2 → 4 ≤ planeX F) (hb : 1 ≤ planeB F)
    {i : ℕ} (hi : i < A₀.size)
    (v : Radial.Vote (A₀.item i) E (planeX F) (planeY F) (planeA F) (planeB F) z.N) :
    Outcome c A₀ P z := by
  let f := Radial.family (planeX F) (planeY F) (planeB F)
  have u := q.refresh f
  obtain ⟨hg,hh,hj⟩ := q.vote_floors he hv p
  refine ⟨f,p.family_vote hy hx hb,.axis u.charged
    ⟨i,hi,v.cls.symm,v.G.trans hg,v.H.trans hh,v.J.trans hj,
      v.g.trans hg,v.h.trans hh,v.j.trans hj,?_⟩⟩
  split
  · exact u.plain
  rename_i hz
  obtain ⟨hf,hn⟩ := v.paid.resolve_left hz
  exact u.axis_paid p hy ht (val_nn _) rfl hf hn
theorem Host.tiny_front (q : Host c E P true z g s t Γ h I D sh cv)
    (he : 1496/100 ≤ E) (hv : dim (planeIdeal P) = 3)
    (p : PlaneLaw P F 1) (hy : 1 ≤ planeY F)
    (hc : Γ.card ≤ 14000*(2130706433*planeB F+30100)) : Outcome c A₀ P z := by
  apply q.small_front
  have b := q.axis_bounds he hv p hy
  have hi := q.axisI
  rw [Entry.I,Dual.B] at hi
  have hi' := mul_le_mul_of_nonneg_right he b.front
  have hg := q.axisG
  have hg' := mul_le_mul_of_nonneg_right he (degreeG_nn q.parent)
  have hn := q.number
  have ht := Nat.cast_le (α:=ℚ) |>.mpr hc
  push_cast at ht
  norm_num [val,unit,Certificate.rat,Census.scale] at hn ⊢
  have hb := p.lowerI q.parent.prime q.parent.size hv
  norm_num [θ] at hb
  linarith only [hi,hi',hg,hg',b.one,hb,b.front,ht,hn]
end Iris71.Geo
end
end

/- AtlasRelayDecision71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
variable {lo hi : ℕ}
open Radial (Voting tinyFee TinyLinear)
theorem Host.vote_graph (q : Host c E P true z g s t Γ h I D sh cv)
    (hc : (c = Dual.first ∧ E = E₁) ∨ (c = Dual.second ∧ E = E₂))
    (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d) (v : InGraph P F H)
    (hy : 1 ≤ planeY F) (hl : lo ≤ h) (hh : h ≤ hi)
    (vote : Voting A₀ E lo hi) (rv : Radial.ValuePrice) (vq : Slope.QuarticPrice) (tn : TinyLinear) :
    Outcome c A₀ P z := by
  have he : 1496/100 ≤ E := by
    rcases hc with ⟨_,rfl⟩|⟨_,rfl⟩ <;> norm_num [E₁,E₂]
  have ht : c.Tangent := by
    rcases hc with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact tangent_first
    exact tangent_second
  have hd := p.degree_one q.parent.prime q.parent.size ((v.lift.fits p.free).polar p.xy hy)
    v.graph.law v.graph.live
  subst d
  have h₂ : TwoLight P := q.parent.light
  obtain ⟨ha,hb⟩ := Radial.seed_positive p v h₂ hy
  obtain ⟨ha',hb'⟩ := q.vote_caps he hv p hy
  have nt := tn q hc hv p v ha hb ha' hb'
  by_cases hx : planeY F ≤ 2 → 4 ≤ planeX F
  · have hq (hx' : planeX F = 4) (hy' : planeY F = 1) (hb₀ : planeB F ≤ 30) :
        Γ.card ≤ 340000*(2130706433*planeB F+30100) :=
      Slope.quartic rv vq q.packet q.tuning q.sample p hy' hx' (by omega) hb le_rfl hb₀ q.labels
    have hm (h₃ : 3 ≤ planeY F) (hu : 0 < tinyFee (planeX F) (planeY F)) :
        Γ.card ≤ 400000*(2130706433*planeB F+30100) := by
      have ht' := nt hu
      rw [ite_eq_right (by omega : planeY F ≠ 2)] at ht'
      exact ht'
    obtain ⟨i,hi',vi⟩ := vote q.packet hl hh q.sample q.labels p v h₂ hy hx ha hb (by omega) hb'
      q.charged.samples q.charged.limit q.number hq hm
    exact q.vote_apply (by linarith only [he]) ht hv p hy hx hb hi' vi
  push Not at hx
  by_cases hy' : planeY F = 1
  · exact q.axis_cubic he hv p v hy' (by omega)
  have h₀ : planeY F = 2 := by omega
  have h₁ := p.xy
  have h₃ : 0 < tinyFee (planeX F) (planeY F) := by
    rcases (show planeX F = 2 ∨ planeX F = 3 by omega) with ha|ha <;>
      rw [ha,h₀] <;> decide
  have hsmall := nt h₃
  rw [ite_eq_left h₀] at hsmall
  exact q.tiny_front he hv p hy hsmall
end Iris71.Geo
end
end

/- AtlasRelayParents71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
variable {lo hi : ℕ}
open Radial (Voting tinyFee TinyLinear)
theorem Host.vote_axis (q : Host c E P true z g s t Γ h I D sh cv)
    (hd : z.N*Census.scale+debit z ≤ Γ.card)
    (hc : (c = Dual.first ∧ E = E₁) ∨ (c = Dual.second ∧ E = E₂))
    (hl : lo ≤ h) (hh : h ≤ hi)
    (vote : Voting A₀ E lo hi) (rv : Radial.ValuePrice) (vq : Slope.QuarticPrice) (tn : TinyLinear) :
    Outcome c A₀ P z := by
  have he : 1496/100 ≤ E := by
    rcases hc with ⟨_,rfl⟩|⟨_,rfl⟩ <;> norm_num [E₁,E₂]
  have he' : 14 ≤ E := by linarith only [he]
  rcases q.parent.projection with hv|⟨hv,F,d,p⟩
  · exact q.hollow_axis hd he' (by rcases hc with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide) hv rv
  by_cases hy : planeY F = 0
  · exact q.scalar_axis hd he' hv p hy rv
  have hy' := Nat.pos_of_ne_zero hy
  have hy₀ : planeY F < p7000 := by
    have hb := (q.axis_bounds he hv p hy').width
    have hx : (planeY F:ℚ) ≤ planeX F := by exact_mod_cast p.xy
    have hy₁ : (planeY F:ℚ) ≤ θ*planeX F + (1-θ)*planeY F := by
      unfold θ
      linarith only [hx]
    have ht := (le_mul_of_one_le_left (le_trans (Nat.cast_nonneg _) hy₁)
      (show (1:ℚ) ≤ d by exact_mod_cast p.pos)).trans (p.lowerG q.parent.size)
    have h₂ : (planeY F:ℚ) ≤ 228 := hy₁.trans (ht.trans hb)
    exact lt_of_le_of_lt (show planeY F ≤ 228 by exact_mod_cast h₂) (by decide)
  rcases p.branch q.parent.prime hy₀ with hp|⟨H,v⟩
  · exact q.axis_proper hd he' hc hv p hy' hp
  exact q.vote_graph hc hv p v hy' hl hh vote rv vq tn
theorem parents (hc : (c = Dual.first ∧ E = E₁) ∨ (c = Dual.second ∧ E = E₂))
    (hl : lo ≤ h) (hh : h ≤ hi)
    (vote : Voting A₀ E lo hi) (rv : Radial.ValuePrice) (vq : Slope.QuarticPrice) (tn : TinyLinear) :
    ParentPrices c A₀ E g s t h := by
  intro P axis z Γ ι κ I D sh cv q hd
  cases axis
  · exact q.linked_phases hd (hc.imp And.left And.left) rv vq
  exact q.vote_axis hd hc hl hh vote rv vq tn
end Iris71.Geo
end
end
