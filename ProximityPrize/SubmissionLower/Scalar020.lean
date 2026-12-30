-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
import ProximityPrize.SubmissionLower.MidBound
import ProximityPrize.SubmissionLower.PlaneCurve
import ProximityPrize.SubmissionLower.SurfaceReduced
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
open Aster71 Aster71.Layers

noncomputable section
namespace Aster71.Trace
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E : Type} [Field E] {P : Ideal (MvPolynomial Coord E)}
  {F G : MvPolynomial Coord E} {s v l r : ℕ} {i : Coord} {w : Set Coord}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
  {B : Box Coord} {j : K → Coord → E} {T : Finset K}

theorem scalar_lower [CharP E 2130706433] (h : Trace B P T j l s v r)
    (hc : Controlled B D T j s v) (hz : affineDegree P ≤ 40000)
    (hs : 25 ≤ s) (hv : 25 ≤ v) (hf : 75000 ≤ r) (hl : l ≤ r)
    (hj : Set.InjOn (fun z => j z 0) (T : Set K)) : Tangent D P := by
  have hmany : 1 < T.card := by
    by_contra! h'
    apply h.excess
    have he : 1 ≤ (r:ℚ)/l := by
      rw [le_div_iff₀ (by exact_mod_cast h.speeds.pos),one_mul]
      exact_mod_cast hl
    exact load_unit h.dim_eq ((show (T.card:ℚ) ≤ 1 by exact_mod_cast h').trans he)
  obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp hmany
  have hm : j x 0 ≠ j y 0 := fun he => hne (hj hx hy he)
  have hu : ∀ w : Finset Coord, ∀ g ∈ supported E (insert 0 (w:Set Coord)), g ∈ P → D g ∈ P := by
    intro w
    induction w using Finset.induction_on with
    | empty =>
      intro g hg hgp
      rw [Finset.coe_empty,show insert (0:Coord) (∅ : Set Coord) = {0} by ext; simp] at hg
      rw [base_vanish h.prime (h.sites _ hx) (h.sites _ hy) hm hg hgp,map_zero]
      exact Ideal.zero_mem _
    | @insert i w hi ih =>
      rw [coe_insert,Set.insert_comm]
      by_cases hed : i = 0
      · subst i
        simpa using ih
      let u := insert (0:Coord) (w:Set Coord)
      have hw₀ : (0:Coord) ∈ u := Set.mem_insert _ _
      have hi' : i ∉ u := by simp [u,hi,hed]
      obtain ⟨g,hg,hwg,hg₀,hdg⟩ := on_pair h.prime h.dim_eq (h.sites _ hx) hz hed
      obtain ⟨f,hf',hfw,hfd,hfp⟩ :=
        pair_rel h.prime (h.sites _ hx) (h.sites _ hy) hm hwg hg hg₀ hdg
      have hd := h.impose hc hf' (k:=9600) (n:=2) (by omega) (by omega) (by omega)
      have hh : f ∈ supported E (insert i u) :=
        supported_mono (Set.insert_subset_insert (Set.singleton_subset_iff.mpr hw₀)) hfw
      exact insert_variable h.prime ih hi' hh hf' hfp (hd 1 (by decide))
  intro g hg
  exact hu univ g (mem_supported.mpr (by simp)) hg

end Aster71.Trace
end

noncomputable section
namespace Aster71.Trace
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E : Type} [Field E] {P I : Ideal (MvPolynomial Coord E)}
  {R H : MvPolynomial Coord E} {s v l r : ℕ}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
  {B : Box Coord} {j : K → Coord → E} {T : Finset K}

/-- With a linear vertical equation the projection degree controls the
whole surface degree. One interval suffices for all the relevant curves. -/
theorem scalar_window {a b : ℚ} {m : ℕ}
    (ha : 0 < a) (ha' : a ≤ 229) (hm : a ≤ 1*m) (hb : 40000 ≤ b)
    (hv : 25 ≤ v) (hr : 75000 ≤ r) (hx : b ≤ 120000*a) :
    ∃ n c k j : ℕ, 2*n ≤ k*v ∧ k+j ≤ r ∧ j ≤ 37000 ∧ c ≤ m ∧ c ≤ n/4 ∧
      (n:ℚ)*a < j*b ∧ ((n:ℚ)*b+1 < c*(n:ℚ)^2/3 ∨
        c ≤ n/100 ∧ (n:ℚ)*b+1 < 99*c*(n:ℚ)^2/200) := by
  refine ⟨400000,min m 4000,32000,2500,by omega,by omega,by decide,
    min_le_left _ _,by omega,?_,?_⟩
  · push_cast; linarith
  right
  refine ⟨by omega,?_⟩
  rcases le_total m 4000 with h|h
  · rw [min_eq_left h]; push_cast; linarith
  rw [min_eq_right h]; push_cast; linarith

theorem scalar_wide [CharP E 2130706433] [Infinite E] (h : Trace B P T j l s v r)
    (hc : Controlled B D T j s v) (hi : I.IsPrime) (hd : dim I = 2)
    (hip : I ≤ P) (ht : Tangent D I) (hr : Prime R) (hm : R ∈ I)
    (hr' : pderiv 3 R ≠ 0) (h₀ : R.totalDegree ≤ 1)
    (hh : H ∈ I) (hh' : pderiv 3 H ∉ I)
    (ha : affineDegree I ≤ 229)
    (hz : 40000 ≤ affineDegree P) (hv : 25 ≤ v) (hfee : 75000 ≤ r)
    (hx : affineDegree P ≤ 120000*affineDegree I)
    (hs : v ≤ s) : Tangent D P := by
  have he := Projection.base_dim hi hd hh hh'
  have hb : (Projection.base I).IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨p,hp,hp'⟩ := Projection.prime_surface hb he
  have hp₀ : Projection.lower E p ∈ I := by
    change p ∈ Projection.base I
    rw [hp'];exact Ideal.mem_span_singleton_self _
  have hp₁ : Projection.lower E p ≠ 0 :=
    (map_ne_zero_iff _ (rename_injective Fin.castSucc (Fin.castSucc_injective 3))).mpr hp.ne_zero
  have hbound : affineDegree I ≤ 1*p.totalDegree := by
    apply (sweep_joint_degree hd hr hm (Projection.independent hp₁ (Projection.lower_degree3 _) hr') hp₀).trans
    exact mul_le_mul (by exact_mod_cast h₀) (Nat.cast_le.mpr (totalDegree_rename_le _ _))
      (by positivity) (by norm_num)
  obtain ⟨n,c,k,j₁,hn,hkj,hj,hm',hn',ht',hspace⟩ :=
    scalar_window (affineDegree_pos hi.ne_top) ha hbound hz hv hfee hx
  have hne : T.Nonempty := by
    by_contra hh
    rw [not_nonempty_iff_eq_empty] at hh
    apply h.excess
    exact load_unit h.dim_eq (by rw [hh,card_empty,Nat.cast_zero]; positivity)
  obtain ⟨z,hz⟩ := hne
  have hsmall := curve_section_bound h.prime h.dim_eq (h.sites z hz) n
  have hlarge : (n:ℚ)*affineDegree P+1 <
      (affineHilbertFunction (Ideal.span {p}) n:ℚ) := by
    rcases hspace with h₀|⟨hd₀,h₀⟩
    · exact h₀.trans_le (section_min hp.ne_zero (Nat.cast_le.mpr hm') hn')
    exact h₀.trans_le (section_tight hp.ne_zero (Nat.cast_le.mpr hm') hd₀)
  rw [affineDegree,show (affineHilbertPolynomial P).natDegree = 1 from h.dim_eq] at hlarge
  norm_num [Nat.factorial] at hlarge
  rw [←hp'] at hlarge
  have hrank := ((Nat.cast_le.mpr (Projection.base_bound P n) :
      (affineHilbertFunction (Projection.base P) n:ℚ) ≤ affineHilbertFunction P n).trans
      hsmall).trans_lt hlarge
  have hsub : Projection.base I ≤ Projection.base P := fun _ hg => hip hg
  obtain ⟨g,hg,hg',hdg⟩ := shrink_section hsub (Nat.cast_lt.mp hrank)
  let L := Projection.lower E g
  have hdg' : L.totalDegree ≤ n := (totalDegree_rename_le _ _).trans hdg
  have hcost : Tariff B s v L k := by
    have hk : 2*n ≤ k*s := hn.trans (Nat.mul_le_mul_left k hs)
    have hk' : 2*n ≤ k*v := hn
    constructor
    · rw [h.speeds.first]
      exact WeightCap.of_total (by omega)
    rw [h.speeds.second]
    have hcap : WeightCap (fun i : Fin 3 => i.val) (g.totalDegree*2) g :=
      weight_ordinary (k:=2) (fun i : Fin 3 => show i.val ≤ 2 by omega) g
    apply (hcap.mono (show g.totalDegree*2 ≤ k*v by omega)).substitute (Projection.lower E).toRingHom
    · intro x
      change WeightCap Fin.val 0 (rename Fin.castSucc (C (σ:=Fin 3) x))
      rw [rename_C];exact WeightCap.const _
    intro i
    change WeightCap Fin.val i.val (rename Fin.castSucc (MvPolynomial.X (R:=E) i))
    rw [rename_X];exact WeightCap.var _
  have hc' : Still D P j₁ L := h.still hcost (t:=1) (by decide) (by omega)
    (fun z hz => thick_one.mpr (h.sites z hz L hg)) hc.samples hc.deriv
  apply trace_tangent hi hd hip h.prime h.dim_eq ht (show L ∉ I from hg') hc' (by omega)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdg')
    (affineDegree_pos hi.ne_top).le) ht'

end Aster71.Trace
end

noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  [Infinite E]

theorem scalar_scale_price (c r l q v : ℕ) (L C₀ : ℚ)
    (hc : 95000 ≤ c) (hr : 47000 ≤ r) (hl : 0 < l)
    (hs : l = 3*q) (hv : 0 < v) (hp : 0 < L) (he : L*((q*v:ℕ):ℚ)^2 ≤ C₀) :
    30000000*v*L ≤ ((c+1:ℚ)/l)*(r/l)*C₀ := by
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity :
      0 ≤ ((c+1:ℚ)/l)*(r/l)))
  rw [div_mul_div_comm,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  rw [hs]
  push_cast
  have hc' : (95000:ℚ) ≤ c := by exact_mod_cast hc
  have hr' : (47000:ℚ) ≤ r := by exact_mod_cast hr
  have hv' : (1:ℚ) ≤ v := by exact_mod_cast (show 1 ≤ v from hv)
  have hh : (270000000 : ℚ) ≤ (c+1:ℚ)*r*v :=
    calc
      _ ≤ (95000:ℚ)*47000*1 := by norm_num
      _ ≤ _ := mul_le_mul (mul_le_mul (by linarith only [hc']) hr'
          (by norm_num) (by positivity)) hv' (by norm_num) (by positivity)
  calc
    _ = 270000000*(L*q^2*v) := by ring
    _ ≤ ((c+1:ℚ)*r*v)*(L*q^2*v) := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = _ := by ring

variable {p₀ : ℕ}
theorem PlaneStable.scalar_closed (h : PlaneStable D T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R p₀)
    (ht : 47000 ≤ p₀) (hι : ι = (lifted E).comp κ₀) (hd : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hv : 0 < v₀) (hl : l ≤ 47000) (h3 : 3 ∣ l) (hi : B₀.T = Fin.val)
    (ha : ∀ i,l*v₀*B₀.S i ≤ B₀.a) (hb : l*v₀ ≤ B₀.b)
    (hR : ShortEq k R)
    (hcut : ChartBound k D ((planeMotion d R).check d b ι (ν Polynomial.X) n r.x) 1) :
    False := by
  have hc := hr.bounds.2.2.2.1
  obtain ⟨F,inst,φ,rfl,⟨g⟩⟩ := h.reconstruct hr (by omega) (by omega) (by omega)
  letI := ((baseMap φ).comp (lifted E : k →+* E)).toAlgebra
  have hbase : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c := fun _ => rfl
  have hs : ∀ z ∈ T,Sees φ (planeMotion d R) g.deriv (j₀ z) := by
    intro z hz A hA _ he
    apply point_le
    intro i
    by_cases hi : i = 3
    · subst i
      have hx : j₀ z 3 = 0 := by
        simpa using (show MvPolynomial.aeval (j₀ z) (MvPolynomial.X 3) = (0:E) from
          h.heavy.sites z hz _ h.top)
      rw [offset,hx,map_zero,sub_zero]
      exact hA h.top
    exact he i (g.orbit.plane_lower i (by omega))
  have hg := g.covered (lifted E) hbase h.jets rfl h.regular hs h.heavy.sites
    hr.bounds.2.2.1 (by omega)
  let L := (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
  have hp : 0 < L := MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.heavy.prime.ne_top
  have hu : Cap (coeffRank k g.A g.B) 2 (204000*v₀*L) := by
    refine g.plane_rank hbase hι hd h.jets.fresh hchar hr hn hn' h.speed₂
      (fun i hi' => by rw [hi];omega) hv h.top h.law hR hcut h.heavy.dim_eq
      (e:=2*L) (by change L<2*L;linarith) ?_
    push_cast
    apply le_of_eq
    ring
  have he (z : K) (hz : z ∈ T) : ∃ t,ReducedBy (RingHom.ker φ) (j₀ z) 2 t := by
    apply regular_two h.heavy.prime h.heavy.dim_eq (h.heavy.sites z hz) h.top
    simp
  have hm := hg.mass h.heavy.prime h.heavy.dim_eq (by decide) he hu
    (b:=30000000*v₀*L) (by
      norm_num [Nat.factorial]
      linarith only [show 0 < (v₀:ℚ)*L by positivity])
  apply h.heavy.excess
  refine cap_mono hm (fun _ => le_rfl) ?_
  have hl' := h.heavy.scale
  obtain ⟨q,hq⟩ := h3
  have hq' : 0 < q := by omega
  apply scalar_scale_price _ _ _ q _ _ _ hc ht hl' hq hv hp
  apply Box.grow_coeff (by positivity) _ _ h.heavy.dim_eq
  · exact fun i => (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : q ≤ l))).trans (ha i)
  · intro i
    rw [hi,mul_comm (q*v₀)]
    refine (Nat.mul_le_mul_right _ (show i.val ≤ 3 by omega)).trans ?_
    rwa [←mul_assoc,←hq]

theorem Trace.scalar_curve {budget : ℕ} (h : Trace B₀ D T j₀ l s v₀ budget) (hfee : 75000 ≤ budget)
    (hjet : JetData f ι (ν Polynomial.X) d j₀ T 2 n)
    (htop : MvPolynomial.X 3 ∈ D) (hlaw : R ∈ D) (hsep : pderiv 2 R ∉ D)
    (hreg : ∀ z ∈ T, (planeMotion d R).Regular d (j₀ z))
    (hsp : (planeMotion d R).Small B₀.T v₀)
    (htan : Tangent ((planeMotion d R).differential d) D)
    (hsing : (planeMotion d R).check d b ι (ν Polynomial.X) n r.x ∈ D)
    (haux : ∃ S ∈ D, active S 2 ∧ ∀ z ∈ T, eval (j₀ z) (pderiv 2 S) ≠ 0)
    (hι : ι = (lifted E).comp κ₀) (hd : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hv : 0 < v₀) (hl : l ≤ 49584) (h3 : 3 ∣ l) (hi : B₀.T = Fin.val)
    (ha : ∀ i,l*v₀*B₀.S i ≤ B₀.a) (hb : l*v₀ ≤ B₀.b)
    (hR : ShortEq k R)
    (hcut : ChartBound k D ((planeMotion d R).check d b ι (ν Polynomial.X) n r.x) 0) :
    False := by
  have hl' := h.speeds.pos
  obtain ⟨F,inst,φ,rfl,hh⟩ := fraction_point D h.prime
  have hD : φ (planeMotion d R).D ≠ 0 := by
    have h₀ : φ (pderiv 2 R) ≠ 0 := hsep
    simpa only [planeMotion,Implicit.motion,map_mul,mul_ne_zero_iff,and_self] using h₀
  obtain ⟨δ,hδ⟩ := Orbit.exists_orbit hh htan hD (by rw [plane_rate,map_mul])
  have hm : ∀ a, φ (MvPolynomial.X 0) ≠ baseMap φ a := by
    intro a ha'
    have hx : MvPolynomial.X 0 - C a ∈ RingHom.ker φ := by
      rw [RingHom.mem_ker,map_sub]
      exact sub_eq_zero.mpr ha'
    have he (z : K) (hz : z ∈ T) : j₀ z 0 = a := by
      have h' := h.sites z hz _ hx
      rwa [aeval_eq_eval,eval_sub,eval_X,eval_C,sub_eq_zero] at h'
    have ht : T.card ≤ 1 := card_le_one.mpr fun z hz y hy => hjet.values hz hy
      ((he z hz).trans (he y hy).symm)
    refine h.excess (load_unit h.dim_eq ?_)
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast (show T.card*l ≤ budget from
      (Nat.mul_le_mul_right l ht).trans (by omega))
  obtain ⟨hd',hx,_⟩ := hr.bounds
  obtain ⟨y,hy,hy',q,hq,hq'⟩ := hδ.pair (b:=b) hjet.constant hjet.unit
    hjet.char hjet.fresh hm (by omega : b.d < r.x) (by omega : 2*r.x ≤ n)
    (RingHom.mem_ker.mp hsing)
  let g : Reconstruction φ b ι (ν Polynomial.X) (planeMotion d R) d n r.x :=
    ⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩
  letI := ((baseMap φ).comp (lifted E : k →+* E)).toAlgebra
  have hbase : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c := fun _ => rfl
  have hs : ∀ z ∈ T,Sees φ (planeMotion d R) g.deriv (j₀ z) := by
    intro z hz A hA _ he
    apply point_le
    intro i
    by_cases hi : i = 3
    · subst i
      have hx : j₀ z 3 = 0 := by
        simpa using (show MvPolynomial.aeval (j₀ z) (MvPolynomial.X 3) = (0:E) from
          h.sites z hz _ htop)
      rw [offset,hx,map_zero,sub_zero]
      exact hA htop
    exact he i (g.orbit.plane_lower i (by omega))
  have hg := g.covered (lifted E) hbase hjet rfl hreg hs h.sites
    hr.bounds.2.2.1 (by omega)
  let L := (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
  have hp : 0 < L := MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.prime.ne_top
  have hu : Cap (coeffRank k g.A g.B) 1 (4*L) := by
    refine g.plane_rank hbase hι hd hjet.fresh hchar hr hn hn' hsp
      (fun i hi' => by rw [hi];omega) hv htop hlaw hR hcut h.dim_eq
      (e:=2*L) (by change L<2*L;linarith) ?_
    push_cast
    apply le_of_eq
    ring
  have he (z : K) (hz : z ∈ T) : ∃ t,ReducedBy (RingHom.ker φ) (j₀ z) 1 t := by
    obtain ⟨S,hS,hA,hV⟩ := haux
    refine Trace.regular_curve h.prime h.dim_eq (h.sites z hz) htop ?_ hS hA (hV z hz)
    simp
  have hm' := hg.mass h.prime h.dim_eq (by decide) he hu
    (b:=45*L) (by
      norm_num [Nat.factorial]
      linarith only [hp])
  apply h.excess
  refine cap_mono hm' (fun _ => le_rfl) ?_
  obtain ⟨w,hw⟩ := h3
  have hw' : 0 < w := by omega
  have hbase' : L * (w:ℚ)^1 ≤ coeff (B₀.chart E) (RingHom.ker φ) 1 := by
    apply Box.grow_coeff hw' _ _ h.dim_eq
    · exact fun i => (Nat.mul_le_mul_right _ (show w ≤ l*v₀ from
        (show w ≤ l by omega).trans (Nat.le_mul_of_pos_right l hv))).trans (ha i)
    intro i
    rw [hi,mul_comm]
    refine (Nat.mul_le_mul_right _ (show i.val ≤ 3 by omega)).trans ?_
    rw [←hw]
    exact (Nat.le_mul_of_pos_right l hv).trans hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hbase' (by positivity))
  rw [pow_one,div_mul_eq_mul_div,le_div_iff₀ (by positivity),hw]
  push_cast
  have hc : (135:ℚ) ≤ budget := by exact_mod_cast (show 135 ≤ budget by omega)
  linarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ L*(w:ℚ) by positivity)]

variable {U : MvPolynomial Coord E}

open Trace in
theorem Trace.scalar_fit [CharP E 2130706433] {c₀ : ℕ} (h : Trace B₀ D T j₀ l s v₀ c₀)
    {i : Coord} (hjet : JetData f ι u d j₀ T i n) (h₀ : M.value = 0)
    (hreg : ∀ z ∈ T, M.Regular d (j₀ z))
    (h₁ : M.Small B₀.S s) (h₂ : M.Small B₀.T v₀)
    (hr : r.Valid b.d) (hn : 2*r.x ≤ n) (hmax : r.surface ≤ 75199)
    (hs : v₀ ≤ s) (hv : 25 ≤ v₀) (hq : 75513 ≤ c₀ ∧ c₀ ≤ 91543)
    (hs' : 75199*s ≤ (c₀-75199)*120000)
    (hl : l ≤ 49584)
    (hp : G.IsPrime) (hd : dim G = 2) (hgd : affineDegree G ≤ 229) (hle : G ≤ D)
    (ht : Tangent (M.differential d) G)
    (hU : Prime U) (hU' : U ∈ G) (hU'' : pderiv 3 U ≠ 0) (hdeg : U.totalDegree ≤ 1)
    (hR : R ∈ G) (hR' : pderiv 3 R ∉ G)
    (hcheck : M.check d b ι u n r.x ∉ G) :
    M.check d b ι u n r.x ∈ D ∧
      Tangent (M.differential d) D := by
  let H := M.check d b ι u n r.x
  obtain ⟨hb,hx,hx',_⟩ := hr.bounds
  have h' : b.d ≤ r.x := by omega
  have hfee : Tariff B₀ s v₀ H (r.wt b.d) :=
    ⟨h₁.check _ _ _ _ h' hn,h₂.check _ _ _ _ h' hn⟩
  have hc := Motion.controlled h₁ h₂ hreg
  have hc' := hr.charges.1
  generalize hδ : (18797:ℕ) = δ at hc' hb
  let t := r.x-δ
  have ht' : 0 < t := by unfold t;omega

  have hlen : (c₀-75199)*t < 2130706433 := by
    have ht₀ : t ≤ 37236 := by unfold t;omega
    exact lt_of_le_of_lt (Nat.mul_le_mul (show c₀-75199 ≤ 17000 by omega) ht₀) (by decide)
  have hw : r.wt b.d ≤ 75199*t :=
    hc'.le.trans (Nat.mul_le_mul_right t hmax)
  have hstill : Still (M.differential d) D ((c₀-75199)*t) H :=
    h.still hfee ht' (by
      have he : 75199*t+(c₀-75199)*t=t*c₀ := by
        rw [← Nat.add_mul,Nat.add_sub_of_le (show 75199 ≤ c₀ by omega),Nat.mul_comm]
      rw [←he]
      exact Nat.add_le_add_right hw _) (hjet.check hreg h₀ b hδ (by omega) hn)
      (fun z hz => Tangent.thickened (hreg z hz).velocity _) hc.deriv
  have htotal : 0 < (c₀-75199)*t := Nat.mul_pos (by omega) ht'
  refine ⟨by simpa using hstill 0 htotal,?_⟩
  by_cases hz : affineDegree D ≤ 40000
  · exact h.scalar_lower hc hz (hv.trans hs) hv (by omega) (by omega) hjet.values
  by_cases hmid : affineDegree D ≤ (120000:ℚ)*affineDegree G
  · exact h.scalar_wide hc hp hd hle ht hU hU' hU'' hdeg hR hR' hgd
      (le_of_not_ge hz) hv (by omega) hmid hs
  refine trace_tangent hp hd hle h.prime h.dim_eq ht hcheck hstill hlen ?_
  have hcost : H.totalDegree ≤ (c₀-75199)*t*120000 := by
    have hh := hfee.first
    rw [h.speeds.first] at hh
    exact (total_of_cap hh).trans ((Nat.mul_le_mul_right s hw).trans (by
      have hbudget := Nat.mul_le_mul_right t hs'
      rw [Nat.mul_right_comm 75199 s, Nat.mul_right_comm (c₀-75199) (120000)] at hbudget
      exact hbudget))
  calc
    _ ≤ (((c₀-75199)*t*120000:ℕ):ℚ)*affineDegree G :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcost) (affineDegree_nonneg _)
    _ = (((c₀-75199)*t:ℕ):ℚ)*((120000:ℚ)*affineDegree G) := by push_cast;ring
    _ < _ := mul_lt_mul_of_pos_left (lt_of_not_ge hmid) (by exact_mod_cast htotal)

def Trace.scalarFee (_s _v : ℕ) : ℕ := 75513

end Aster71
end

namespace Scalar7109.Layers
export Aster71.Layers (debit Stage roomAt strength charge charge_nonneg renormalize vRate sRate originRate costH costM Gauge gauge Tested Margin center density row occupancy powers gross premium basic premium_pos)
end Scalar7109.Layers

section

noncomputable section
namespace Scalar7109.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {N : ℕ} {h k c Z₀ d : ℚ}

def bill (h k c Z₀ d : ℚ) (N e : ℕ) :=
  ∑ i ∈ range N,row h k c Z₀ d N e i

def sheets (B : Box Coord) (l b u a w r t z : ℕ) (ε f : ℚ) (X₀ N e : ℕ) :=
  bill (strength B l b u) (charge B l b u b u) (charge B l b u r t)
    (center B l b u a w r t z ε) (density f X₀) N e

theorem triangle_bound (h k c Z₀ d : ℚ) (N : ℕ) (S : Finset J) (e : J → ℕ) :
    (∑ j ∈ range N, ∑ i ∈ range (j+1), ∑ x ∈ S,cell h k c Z₀ d (e x) i (j+1)) ≤
      ∑ x ∈ S,bill h k c Z₀ d N (e x) := by
  refine (triangle (fun i j => ∑ x ∈ S,cell h k c Z₀ d (e x) i j)
    (fun i j => sum_nonneg fun _ _ => cell_pos ..) N).trans_eq ?_
  unfold bill row
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl (fun i _ => sum_comm)

end Scalar7109.Layers
end
end

section

noncomputable section
namespace Scalar7109.Layers
open Finset
open scoped Classical
variable {i j x n m N e : ℕ} {h k c d p q y r s z a b t : ℚ}

theorem bill_centered (he : 1 ≤ e) (hc : 0 ≤ c) (hd : 0 < d)
    (hh : 0 < h) (hk : 0 < k+c) (z : ℚ) (N : ℕ) :
    bill h k c z d N e ≤
      ((e:ℚ)-1)*premium h z (k+c) N + basic h z (k+c) (c+d) N * (c+d)/(c+e*d) := by
  have hq : 0 < c+e*d := by positivity
  refine (sum_le_sum (s:=range N) (fun i _ => row_centered he hc hd h k z N i)).trans_eq ?_
  simp only [sum_add_distrib,←sum_div,mul_assoc ((e:ℚ)-1),←mul_sum]
  rw [moment hk]
  unfold basic gross premium
  rw [show (∑ i ∈ range N,fourth (z-(c+d)/2-i*(k+c)))=powers (z-(c+d)/2) (k+c) N 4 from rfl]
  generalize powers z (k+c) N 3 = x₁
  generalize powers z (k+c) N 4 = x₂
  generalize powers (z-(c+d)/2) (k+c) N 4 = x₃
  have hq' : 0 < c+d := by positivity
  field_simp

theorem bill_split (he : 1 ≤ e) (hc : 0 < c) (hd : 0 < d)
    (hh : 0 < h) (k z : ℚ) (N : ℕ) :
    bill h k c z d N e ≤
      gross h z (k+c) N / c - e*d*gross h z (k+e*c) N/(c*(c+e*d)) := by
  have hq : 0 < c+e*d := by positivity
  refine (sum_le_sum (s:=range N) (fun i _ => row_split he hc hd hh k z N i)).trans_eq ?_
  rw [sum_sub_distrib,←sum_div,←sum_div,←mul_sum]
  unfold gross
  rw [show (∑ i ∈ range N,fourth (z-i*(k+c)))=powers z (k+c) N 4 from rfl,
      show (∑ i ∈ range N,fourth (z-i*(k+e*c)))=powers z (k+e*c) N 4 from rfl]
  generalize powers z (k+c) N 4 = x₁
  generalize powers z (k+e*c) N 4 = x₂
  field_simp

end Scalar7109.Layers
end
end

section

noncomputable section
namespace Scalar7109.Layers
open Finset
open scoped Classical
variable {i j x n m N e : ℕ} {h k c d p q y r s z a b t : ℚ}

def Bound (h k c z d : ℚ) (N m : ℕ) (a t : ℚ) :=
  0 ≤ t ∧ ∀ e : ℕ,1 ≤ e → e ≤ m → bill h k c z d N e ≤ a+((e:ℚ)-1)*e*t

theorem centered_bound (hc : 0 ≤ c) (hd : 0 < d) (hh : 0 < h) (hk : 0 < k+c)
    (ht : 0 ≤ t)
    (hp : premium h z (k+c) N ≤ t ∨
      (premium h z (k+c) N)^2*(c+d) ≤ 4*basic h z (k+c) (c+d) N*t*d) (m : ℕ) :
    Bound h k c z d N m (basic h z (k+c) (c+d) N) t := by
  refine ⟨ht,fun e he _ => ?_⟩
  exact (bill_centered he hc hd hh hk z N).trans (excess_bound hc hd
    (by exact_mod_cast he) ht (div_nonneg (gross_pos ..) (by positivity)) hp)

end Scalar7109.Layers
end
end

section

noncomputable section
namespace Scalar7109.Layers
open Finset
open scoped Classical
variable {i j x n m N e : ℕ} {h k c d p q y r s z a b t : ℚ}

theorem split_bound {l : ℕ} (hc : 0 < c) (hd : 0 < d) (hh : 0 < h)
    (hm : 2 ≤ m) (ht : 0 ≤ t)
    (hs : ∀ e : ℕ,2 ≤ e → e < m →
      d*(gross h z (k+c) N/(c+d)-e*gross h z (k+e*c) N/(c+e*d)) ≤ t*c*e*((e:ℚ)-1))
    (hb : m ≤ l →
      d*(gross h z (k+c) N-gross h z (k+m*c) N) ≤ t*c*(c+d)*m*((m:ℚ)-1)) :
    Bound h k c z d N l (gross h z (k+c) N/(c+d)) t := by
  refine ⟨ht,fun e he hl => (bill_split he hc hd hh k z N).trans
    (split_price hc hd (by exact_mod_cast he) ?_)⟩
  rcases lt_or_ge e m with hem|hem
  · by_cases he' : 2 ≤ e
    · exact hs e he' hem
    have he' : e = 1 := by omega
    simp [he']
  exact gross_tail hc hd (by exact_mod_cast (show 1 < m from hm))
    (by exact_mod_cast hem) ht (hb (hem.trans hl))

end Scalar7109.Layers
end
end

section

noncomputable section
namespace Scalar7109.Layers
open Finset
open scoped Classical
variable {i j x n m N e : ℕ} {h k c d p q y r s z a b t : ℚ}

variable {A κ σ : ℚ}

def Valid (h k c z d : ℚ) (N m : ℕ) (A κ σ : ℚ) : Prop :=
  ∀ {J : Type} (S : Finset J) (w : J → ℕ), S.Nonempty →
    (∀ x ∈ S,1 ≤ w x ∧ w x ≤ m) →
    d*(∑ x ∈ S,((w x:ℚ)-1)*w x) ≤ S.card*κ →
    (S.card:ℚ)*A + (∑ x ∈ S,bill h k c z d N (w x)) < (S.card:ℚ)*σ

theorem Bound.valid (hb : Bound h k c z d N m a t)
    (hd : 0 < d) (ht : A+a+κ*t/d < σ) :
    Valid h k c z d N m A κ σ := by
  intro J S w hS hw hbudget
  have hl := sum_le_sum (s:=S) (fun x hx => hb.2 _ (hw x hx).1 (hw x hx).2)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,←sum_mul] at hl
  have h₀ : (0:ℚ) < S.card := Nat.cast_pos.mpr (card_pos.mpr hS)
  have hu := mul_le_mul_of_nonneg_right hbudget hb.1
  have h₁ : (∑ x ∈ S,((w x:ℚ)-1)*w x)*t ≤ S.card*(κ*t/d) := by
    rw [←mul_div_assoc,le_div_iff₀ hd]
    linarith only [hu]
  linarith only [hl,h₁,mul_lt_mul_of_pos_left ht h₀]

theorem strict_blend (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p+q = 1)
    (hr : r < z) (ht : t < z) : p*r+q*t < z := by
  have he := congrArg (fun y => y*z) hs
  rcases hp.eq_or_lt with hh|hh
  · subst p
    simp only [zero_add] at hs
    simpa [hs] using ht
  linarith only [he,mul_lt_mul_of_pos_left hr hh,mul_le_mul_of_nonneg_left ht.le hq]

variable {h₁ k₁ c₁ z₁ A₁ h₂ k₂ c₂ z₂ A₂ : ℚ}

theorem bill_blend (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p+q = 1)
    (hh : 0 < h) (ha : 0 < h₁) (hb : 0 < h₂)
    (eh : h = p*h₁+q*h₂) (ek : k = p*k₁+q*k₂)
    (ec : c = p*c₁+q*c₂) (ez : z = p*z₁+q*z₂)
    (d : ℚ) (N e : ℕ) :
    bill h k c z d N e ≤ p*bill h₁ k₁ c₁ z₁ d N e + q*bill h₂ k₂ c₂ z₂ d N e := by
  unfold bill row cell
  rw [mul_sum,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun j _ => scaled_chord hp hq hh ha hb eh ?_
  rw [ez,ek,ec]
  linarith only [congrArg (fun y => y*d*debt (i+j+1) i e) hs]

theorem Valid.blend (h₀ : Valid h₁ k₁ c₁ z₁ d N m A₁ κ σ)
    (h₃ : Valid h₂ k₂ c₂ z₂ d N m A₂ κ σ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p+q = 1)
    (hh : 0 < h) (ha : 0 < h₁) (hb : 0 < h₂)
    (eh : h = p*h₁+q*h₂) (ek : k = p*k₁+q*k₂)
    (ec : c = p*c₁+q*c₂) (ez : z = p*z₁+q*z₂)
    (eA : A ≤ p*A₁+q*A₂) :
    Valid h k c z d N m A κ σ := by
  intro J S w hS hw hbudget
  have h₄ := sum_le_sum (s:=S) (fun x _ => bill_blend hp hq hs hh ha hb eh ek ec ez d N (w x))
  rw [sum_add_distrib,←mul_sum,←mul_sum] at h₄
  have h₅ := strict_blend hp hq hs (h₀ S w hS hw hbudget) (h₃ S w hS hw hbudget)
  linarith only [h₄,h₅,mul_le_mul_of_nonneg_left eA (Nat.cast_nonneg S.card)]

end Scalar7109.Layers
end
end

section

noncomputable section
namespace Scalar7109.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {P : ℕ → MvPolynomial Coord E → Prop} {N l : ℕ} {f κ ε σ : ℚ}

structure Supply (T : Finset J) (y : J → Coord → E) (a w N : ℕ)
    (P : ℕ → MvPolynomial Coord E → Prop) (σ : ℚ) where
  spaces : ℕ → Submodule E (MvPolynomial Coord E)
  proper : ∀ j < N,Stage T y a w (j+1) (spaces j)
  rows : ∀ j < N,spaces j ≤ Submodule.span E {F | P (j+1) F}
  lower : σ ≤ ((∑ j ∈ range N,finrank E (spaces j):ℕ):ℚ)

namespace Supply
variable (h : Supply T y a w N P σ)
include h

theorem extra (hp : Prior D T y a w r t z)
    (hH : TypeCap H b u) (hc : IsRelPrime D H)
    (hs : (occupancy a w b u r t z N:ℚ) < σ) :
    ∃ j < N, ∃ F,P (j+1) F ∧ ¬H^(j+1) ∣ F := by
  by_contra! ht
  have hh (j) (hj : j < N) : ∀ F ∈ h.spaces j,H^(j+1) ∣ F := by
    have hm : Submodule.span E {F | P (j+1) F} ≤
        (Ideal.span {H^(j+1)}).restrictScalars E :=
      Submodule.span_le.mpr (fun F hF => Ideal.mem_span_singleton.mpr (ht j hj F hF))
    exact fun F hF => Ideal.mem_span_singleton.mp (hm (h.rows j hj hF))
  apply hs.not_ge
  refine h.lower.trans (Nat.cast_le.mpr (sum_le_sum fun j hj => ?_))
  exact (h.proper j (mem_range.mp hj)).forced hp hH hc (hh _ (mem_range.mp hj))

theorem layer [Infinite E]
    (hd : Tested B H b u l S y e f κ)
    (hp : Prior D T y a w r t z) (hS : S ⊆ T) (hD : ∀ x ∈ S,eval (y x) D ≠ 0)
    (hm : Margin B b u l a w S.card f κ ε)
    (hh : 0 < strength B l b u) (hj : j < N) :
    (S.card:ℚ)*finrank E (h.spaces j) ≤
      (S.card:ℚ)*roomAt a w b u r t z (j+1) +
      ∑ i ∈ range (j+1), ∑ x ∈ S,
        cell (strength B l b u) (charge B l b u b u) (charge B l b u r t)
          (center B l b u a w r t z ε) (density f S.card) (e x) i (j+1) := by
  have hH : TypeCap H b u := by
    have h₁ := hd.model.degree
    have h₂ := hd.model.index
    rw [hd.model.room.first,one_weight] at h₁
    rw [hd.model.room.second] at h₂
    exact ⟨hd.model.prime,h₁,h₂⟩
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ((h.proper j hj).rank hp hH))
    (Nat.cast_nonneg S.card : (0:ℚ) ≤ _)).trans ?_
  rw [Nat.cast_add,Nat.cast_sum,mul_add,mul_sum]
  exact add_le_add le_rfl (sum_le_sum fun i _ =>
    hd.average_bound hm hp (h.proper j hj) hS hD hh i)

theorem account [Infinite E]
    (hd : Tested B H b u l S y e f κ)
    (hp : Prior D T y a w r t z) (hS : S ⊆ T) (hD : ∀ x ∈ S,eval (y x) D ≠ 0)
    (hm : Margin B b u l a w S.card f κ ε)
    (hh : 0 < strength B l b u) :
    (S.card:ℚ)*σ ≤ (S.card:ℚ)*occupancy a w b u r t z N +
      ∑ x ∈ S,sheets B l b u a w r t z ε f S.card N (e x) := by
  have h₀ := sum_le_sum (s:=range N) fun j hj =>
    h.layer hd hp hS hD hm hh (mem_range.mp hj)
  rw [sum_add_distrib,←mul_sum,←mul_sum,←Nat.cast_sum,←Nat.cast_sum] at h₀
  exact (mul_le_mul_of_nonneg_left h.lower (Nat.cast_nonneg _)).trans
    (h₀.trans (add_le_add le_rfl (triangle_bound ..)))

end Supply
end Scalar7109.Layers
end
end

noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  [Infinite E]

variable {U V : MvPolynomial Coord E}
variable {L : MvPolynomial Coord E}

theorem Trace.scalar_rate [CharP E 2130706433]
    (hjet : JetData f ι (ν Polynomial.X) d j₀ T 2 n)
    (he : Speeds B₀ l s v₀) (hι : ι = (lifted E).comp κ₀) (hd' : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hl : l ≤ 49584) (h3 : 3 ∣ l) (ha : l*v₀ ≤ B₀.a)
    (hs : v₀ ≤ s) (hv : 25 ≤ v₀) (hs' : s ≤ 438) (hprice : 75513 ≤ Trace.scalarFee s v₀)
    (hp : G.IsPrime) (hd : dim G = 2) (htop : MvPolynomial.X 3 ∈ G)
    (ht : Tangent ((planeMotion d R).differential d) G)
    (h₁ : (planeMotion d R).Small B₀.S s) (h₂ : (planeMotion d R).Small B₀.T v₀)
    (hreg : ∀ z ∈ T, (planeMotion d R).Regular d (j₀ z))
    (hR : R ∈ G) (hpR : Prime R) (hdeg : R.totalDegree ≤ 229)
    (hRk : ShortEq k R) (hact : active R 2) (hneq : ∀ z ∈ T, eval (j₀ z) (pderiv 2 R) ≠ 0)
    (hcheck : (planeMotion d R).check d b ι (ν Polynomial.X) n r.x ∉ G) :
    RateCap (B₀.chart E) G T j₀ (fun _ => 1) 1 ((Trace.scalarFee s v₀)/(l:ℚ)) := by
  have ho : MvPolynomial.X 3 ∉ Ideal.span {R} := Census.outside hpR (hact.silent (by decide))
  have hg : affineDegree G ≤ 229 := by
    refine (Trace.joint_degree hd hpR hR ho htop).trans ?_
    rw [totalDegree_X,Nat.cast_one,mul_one]
    exact_mod_cast (show R.totalDegree ≤ 229 by omega)
  intro D hle hprime hdim
  let U₁ := incident D T j₀
  have hY : U₁ ⊆ T := incident_sub
  have hj := hjet.sub hY (le_refl 2)
  rw [←load_incident]
  by_contra hex
  have h : Trace B₀ D U₁ j₀ l s v₀ (Trace.scalarFee s v₀) :=
    ⟨hprime,hdim,he,hj.inj,fun z hz => (mem_incident.mp hz).2,by simpa using hex⟩
  have hy : U₁.Nonempty := by
    by_contra! hh
    exact hex (load_unit hdim (by change (U₁.card:ℚ) ≤ _;rw [hh,card_empty,Nat.cast_zero];positivity))
  obtain ⟨y,hy⟩ := hy
  have hrd : pderiv 2 R ∉ D := fun h' => hneq y (hY hy)
    (by rw [←aeval_eq_eval];exact h.sites y hy _ h')
  have hreg' := fun z hz => hreg z (hY hz)
  have hpd : pderiv 3 (MvPolynomial.X (R:=E) 3 : MvPolynomial Coord E) ∉ G := by
    rw [pderiv_X_self]
    exact hp.one_notMem
  have hcost : 75199*s ≤ (Trace.scalarFee s v₀-75199)*120000 := by
    unfold Trace.scalarFee
    omega
  obtain ⟨hc,hc'⟩ := h.scalar_fit hj rfl hreg' h₁ h₂ hr (by omega) hr.ceiling hs hv
    (by unfold Trace.scalarFee; decide) hcost hl hp hd hg hle
    ht MvPolynomial.prime_X htop (by simp) (by simp) htop hpd hcheck
  refine h.scalar_curve (by omega) hj (hle htop) (hle hR) hrd hreg' h₂ hc' hc
    ⟨R,hle hR,hact,fun z hz => hneq _ (hY hz)⟩ hι hd' hchar hr hn hn'
    he.index hl h3 he.second (by intro i;rwa [he.first,mul_one]) he.vertical hRk ?_
  intro J hjp hjd hgen hcheck'
  have hju := hgen _ (hle hR) hRk
  have hjv := hgen _ (hle htop) (Plane.short_top k)
  have hjdim := prime_second hpR hju ho hjv
  by_contra! hdim'
  have hj2 : dim J = 2 := by omega
  have hjg : J ≤ G := by
    intro F hF
    obtain ⟨n',q,hq₂,he⟩ := Trace.clear_top (A:=1) (Z₀:=0) (by simp [active]) (by simp [active]) F
    have hshift (I : Ideal (MvPolynomial Coord E)) (hI : MvPolynomial.X 3 ∈ I) : q-F ∈ I := by
      apply Ideal.Quotient.eq.mp
      simpa using he I (by simpa using hI)
    have hm := Plane.divisible hjp hj2 hjv hpR hju hact (show q ∈ J from by
      simpa using J.add_mem (hshift J hjv) hF) hq₂
    have hqg : q ∈ G := (Ideal.span_singleton_le_iff_mem _).mpr hR hm
    simpa using G.sub_mem hqg (hshift G htop)
  exact hcheck (hjg hcheck')

end Aster71
end
