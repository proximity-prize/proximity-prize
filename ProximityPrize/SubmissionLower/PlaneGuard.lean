import ProximityPrize.SubmissionLower.Arc013
import ProximityPrize.SubmissionLower.Arc018
import ProximityPrize.SubmissionLower.SurfaceOrbit
import ProximityPrize.SubmissionLower.SurfaceElim
import ProximityPrize.SubmissionLower.Slateord7_8

set_option linter.all false
set_option Elab.async false

section UnitPlaneGuard
set_option linter.unusedSectionVars false

section
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical

local notation "Coord" => Fin 4
variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {n b s v l w p : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i : Coord}
  {f : Family} {ι : K →+* E} {u : E} {j : K → Coord → E}
  {T S : Finset K} {B : Box Coord} {r : Rate} {basis : f.Basis}
  {P : Ideal (MvPolynomial Coord E)}

variable {F : Type} [Field F] {φ : MvPolynomial Coord E →+* F} {c : ℚ} {m : ℕ}

structure PlaneStable (P : Ideal (MvPolynomial Coord E)) (S : Finset K)
    (basis : f.Basis) (ι : K →+* E) (u : E) (d : Derivation ℤ E E)
    (j : K → Coord → E) (n : ℕ) (r : Rate) (B : Box Coord) (l s v : ℕ)
    (Q : MvPolynomial Coord E) (p₀ : ℕ) : Prop where
  heavy : Heavy B P S j s v l ((r.c+1:ℚ)/l) p₀
  jets : JetData f ι u d j S 2 n
  top : MvPolynomial.X 3 ∈ P
  law : Q ∈ P
  sep : pderiv 2 Q ∉ P
  regular : ∀ z ∈ S, (planeMotion d Q).Regular d (j z)
  speed₁ : (planeMotion d Q).Small B.S s
  speed₂ : (planeMotion d Q).Small B.T v
  tangent : Tangent ((planeMotion d Q).differential d) P
  singular : (planeMotion d Q).check d basis ι u n r.x ∈ P

variable {p₀ : ℕ}
theorem PlaneStable.reconstruct (h : PlaneStable P T basis ι u d j n r B l s v Q p₀)
    (hr : r.Valid basis.d) (hn : 2*r.x ≤ n) (hl : l ≤ r.c) (ht : l ≤ p₀) :
    ∃ (F : Type) (_ : Field F) (φ : MvPolynomial Coord E →+* F), P = RingHom.ker φ ∧
      Nonempty (Reconstruction φ basis ι u (planeMotion d Q) d n r.x) := by
  obtain ⟨F,inst,φ,rfl,hh⟩ := fraction_point P h.heavy.prime
  have hD : φ (planeMotion d Q).D ≠ 0 := by
    have h₀ : φ (pderiv 2 Q) ≠ 0 := h.sep
    simpa only [planeMotion,Implicit.motion,map_mul,mul_ne_zero_iff,and_self] using h₀
  obtain ⟨δ,hδ⟩ := Orbit.exists_orbit hh h.tangent hD (by rw [plane_rate,map_mul])
  have hl' := h.heavy.scale
  have h₁ : 1 ≤ (r.c+1:ℚ)/l := by
    rw [le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast (show l ≤ r.c+1 by omega)
  have h₂ : 1 ≤ (p₀:ℚ)/l := by rw [le_div_iff₀ (by positivity),one_mul];exact_mod_cast ht
  have hm := h.heavy.moving (one_le_mul_of_one_le_of_one_le h₁ h₂) h.jets.values
  obtain ⟨hd,hx,_⟩ := hr.bounds
  obtain ⟨y,hy,hy',q,hq,hq'⟩ := hδ.pair (b:=basis) h.jets.constant h.jets.unit
    h.jets.char h.jets.fresh hm (by omega : basis.d < r.x) hn (RingHom.mem_ker.mp h.singular)
  exact ⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩⟩⟩

end Aster71
end
end

section
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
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

variable {p₀ : ℕ}
theorem PlaneStable.closed (h : PlaneStable D T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R p₀)
    (ht : 49584 ≤ p₀) (hι : ι = (lifted E).comp κ₀) (hd : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hv : 0 < v₀) (hl : l ≤ 49584) (h3 : 3 ∣ l) (hi : B₀.T = Fin.val)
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
  apply scale_price _ _ _ q _ _ _ hc ht hl' hq hv hp
  apply Box.grow_coeff (by positivity) _ _ h.heavy.dim_eq
  · exact fun i => (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : q ≤ l))).trans (ha i)
  · intro i
    rw [hi,mul_comm (q*v₀)]
    refine (Nat.mul_le_mul_right _ (show i.val ≤ 3 by omega)).trans ?_
    rwa [←mul_assoc,←hq]

end Aster71
end

end
end UnitPlaneGuard

section UnitPlaneIdeal
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E : Type} [Field E] {P : Ideal (MvPolynomial Coord E)}
  {F Q : MvPolynomial Coord E} {i : Coord} {d : Derivation ℤ E E}

theorem divisible [Infinite E] (hp : P.IsPrime) (hd : dim P = 2)
    (hx : MvPolynomial.X 3 ∈ P) (hq : Prime Q) (hQ : Q ∈ P) (ha : active Q 2)
    (hf : F ∈ P) (h : active F 2) : F ∈ Ideal.span {Q} := by
  have hdim := Projection.base_dim hp hd hx (by rw [pderiv_X_self];exact hp.one_notMem)
  have hp' : (Projection.base P).IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨g,_,hg⟩ := Projection.prime_surface hp' hdim
  have hmem : Projection.lower E g ∈ P := by
    change g ∈ Projection.base P
    rw [hg]
    exact Ideal.mem_span_singleton_self _
  have hdvd (R : MvPolynomial Coord E) (hR : R ∈ P) (hr : active R 2) :
      Projection.lower E g ∣ R := by
    have h' : Projection.sectionAt 0 R ∈ Projection.base P := by
      change Projection.lower E (Projection.sectionAt 0 R) ∈ P
      rwa [Projection.back hr]
    rw [hg,Ideal.mem_span_singleton] at h'
    simpa only [Projection.back hr] using map_dvd (Projection.lower E) h'
  obtain ⟨r,he⟩ := hdvd Q hQ ha
  have hr := (hq.irreducible.isUnit_or_isUnit he).resolve_left
    (fun hu => hp.ne_top (P.eq_top_of_isUnit_mem hmem hu))
  apply Ideal.mem_span_singleton.mpr
  refine dvd_trans ?_ (hdvd F hf h)
  rw [he]
  obtain ⟨v,hv⟩ := (show r ∣ 1 from hr.dvd)
  exact ⟨v,by rw [mul_assoc,←hv,mul_one]⟩

theorem tangent [Infinite E] (hp : P.IsPrime) (hd : dim P = 2)
    (hx : MvPolynomial.X 3 ∈ P) (hq : Prime Q) (hQ : Q ∈ P) (ha : active Q 2) :
    Tangent ((planeMotion d Q).differential d) P := by
  intro G hG
  obtain ⟨n,q,hq₂,he⟩ := Trace.clear_top (A:=1) (Z₀:=0) (by simp [active]) (by simp [active]) G
  have ht (I : Ideal (MvPolynomial Coord E)) (hI : MvPolynomial.X 3 ∈ I) : q-G ∈ I := by
    apply Ideal.Quotient.eq.mp
    simpa using he I (by simpa using hI)
  have hm := divisible hp hd hx hq hQ ha (show q ∈ P from by
    simpa using P.add_mem (ht P hx) hG) hq₂
  let D := (planeMotion d Q).differential d
  have hf : D Q ∈ Ideal.span {Q} := by unfold D;rw [plane_fixed];exact Ideal.zero_mem _
  have hx' : D (MvPolynomial.X 3) ∈ Ideal.span {MvPolynomial.X 3} := by
    simp [D,planeMotion,Motion.differential,dr_X,Implicit.motion,Implicit.W,after]
  have h₁ : D q ∈ P :=
    (Ideal.span_singleton_le_iff_mem _).mpr hQ (Tangent.principal hf _ hm)
  have h₂ : D (q-G) ∈ P := (Ideal.span_singleton_le_iff_mem _).mpr hx
    (Tangent.principal hx' _ (ht _ (Ideal.mem_span_singleton_self _)))
  rw [map_sub] at h₂
  simpa using P.sub_mem h₁ h₂

theorem short_top (k : Type) [Field k] [Algebra (Polynomial k) E]
    [IsFractionRing (Polynomial k) E] : ShortEq k (MvPolynomial.X 3 : MvPolynomial Coord E) := by
  have h : PolyBox k 0 (1 : MvPolynomial Coord E) := by
    intro i
    rw [coeff_one]
    split
    · exact ⟨1,by simp,by simp⟩
    · exact ⟨0,by simp,by simp⟩
  have hx := h.var 3
  rw [mul_one] at hx
  exact hx.short (by decide) (by simp)

end Aster71.Plane
end
end UnitPlaneIdeal

section UnitPlaneCurve
set_option autoImplicit false

section PlaneCurve
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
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

theorem Trace.plane_closed {budget : ℕ} (h : Trace B₀ D T j₀ l s v₀ budget) (hfee : 77750 ≤ budget)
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

end Aster71
end
end PlaneCurve

section PlaneTrace
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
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


theorem Trace.flat_rate [CharP E 2130706433]
    (hjet : JetData f ι (ν Polynomial.X) d j₀ T 2 n)
    (he : Speeds B₀ l s v₀) (hι : ι = (lifted E).comp κ₀) (hd' : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hl : l ≤ 49584) (h3 : 3 ∣ l) (ha : l*v₀ ≤ B₀.a)
    (hs : 96 ≤ s) (hv : 96 ≤ v₀) (hs' : s ≤ 438)
    (hp : G.IsPrime) (hd : dim G = 2) (htop : MvPolynomial.X 3 ∈ G)
    (ht : Tangent ((planeMotion d R).differential d) G)
    (h₁ : (planeMotion d R).Small B₀.S s) (h₂ : (planeMotion d R).Small B₀.T v₀)
    (hreg : ∀ z ∈ T, (planeMotion d R).Regular d (j₀ z))
    (hR : R ∈ G) (hpR : Prime R) (hdeg : R.totalDegree ≤ 275)
    (hRk : ShortEq k R) (hact : active R 2) (hneq : ∀ z ∈ T, eval (j₀ z) (pderiv 2 R) ≠ 0)
    (hcheck : (planeMotion d R).check d b ι (ν Polynomial.X) n r.x ∉ G) :
    RateCap (B₀.chart E) G T j₀ (fun _ => 1) 1 (79256/(l:ℚ)) := by
  have ho : MvPolynomial.X 3 ∉ Ideal.span {R} := Census.outside hpR (hact.silent (by decide))
  have hg : affineDegree G ≤ 1610000 := by
    refine (Trace.joint_degree hd hpR hR ho htop).trans ?_
    rw [totalDegree_X,Nat.cast_one,mul_one]
    exact_mod_cast (show R.totalDegree ≤ 1610000 by omega)
  intro D hle hprime hdim
  let U₁ := incident D T j₀
  have hY : U₁ ⊆ T := incident_sub
  have hj := hjet.sub hY (le_refl 2)
  rw [←load_incident]
  by_contra hex
  have h : Trace B₀ D U₁ j₀ l s v₀ 79256 :=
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
  obtain ⟨hc,hc'⟩ := h.long hj rfl hreg' h₁ h₂ hr (by omega) hr.ceiling hs hv hs' hl hp hd hg hle
    ht MvPolynomial.prime_X htop (by simp) (by simp) htop hpd hcheck
  refine h.plane_closed (by decide) hj (hle htop) (hle hR) hrd hreg' h₂ hc' hc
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
end PlaneTrace

section PlaneCap
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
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

variable {D : Ideal (MvPolynomial Coord E)} {G : Graph E} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  {i₀ : Coord} [Infinite E]

namespace Census
open MvPolynomial
variable {b₀ u₀ : ℕ} {w₀ : K → ℕ} {a₀ : ℚ}
  [CharP E 2130706433]


def planeFee (s v : ℕ) : ℕ :=
  if 96 ≤ s ∧ 96 ≤ v ∧ s ≤ 438 then 5967950000 else 7718000000

theorem planeFee_pos (s v : ℕ) : 0 < planeFee s v := by
  unfold planeFee
  split <;> decide

theorem thin_surface (hm : Model B₀ R b₀ u₀)
    (hj : JetData f ι (ν Polynomial.X) d j₀ T i₀ n)
    (hr : r.Valid b.d) (hd : PhysicalBase k d ι n)
    (hvar : i₀ ∈ R.vars) (ha : active R i₀) (hi : i₀ < 3)
    (hz : ∀ z ∈ T, ∀ i : Coord, i₀ < i → j₀ z i = 0)
    (hs : Speeds B₀ 6 s v₀) (hb : 2*(b₀-1) ≤ s) (hw : 2*(u₀-i₀.val)+1 ≤ v₀)
    (hdeg : b₀ ≤ 275) (hR : ShortEq k R) :
    RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _ => 1) 2 ((planeFee s v₀:ℚ)/(6:ℚ)^2) := by
  have hl : Law R i₀ b₀ u₀ := ⟨hm.law.ordinary,hm.law.index,ha⟩
  have hβ := hr.bounds.2.2.2.2.2.2.2.2.2.1
  have hc₀ := hr.bounds.2.2.2.1
  have ht := hr.bounds.2.2.2.2.2.1
  have hx := hr.bounds.2.2.1
  have hn := hd.length
  intro P hP hprime hdim
  let U := incident P T j₀
  let C₀ := (r.c+1:ℚ)/6
  let A := if 96 ≤ s ∧ 96 ≤ v₀ ∧ s ≤ 438 then (5967818288:ℚ)/6^2 else C₀*((r.surface:ℚ)/6)
  have hc' : (r.c:ℚ)+1 ≤ 117790 := by exact_mod_cast (show r.c+1 ≤ 117790 by have := hr.tight;omega)
  have ha' : C₀*(49584/6) ≤ A := by
    unfold A
    split
    · unfold C₀;linarith only [hc']
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (by exact_mod_cast (show 49584 ≤ r.surface from ht)) (by norm_num)) (by unfold C₀;positivity)
  have hent : A+C₀*(1/6) ≤ (planeFee s v₀:ℚ)/6^2 := by
    unfold planeFee A
    split
    · unfold C₀;push_cast;linarith only [hc']
    exact hr.scalar_end (l:=6)
  have hdirect : A ≤ (planeFee s v₀:ℚ)/6^2 := le_trans (le_add_of_nonneg_right
    (by unfold C₀;positivity)) hent
  let M := coeff (B₀.chart E) P 2
  have hm₀ : 0 ≤ M := coeff_nonneg hdim.le
  have hC : 0 ≤ C₀ := by unfold C₀;positivity
  have hU : U ⊆ T := incident_sub
  have hv (z : K) (hu : z ∈ U) : j₀ z ∈ zeroLocus E P := (mem_incident.mp hu).2
  have h := hj.sub hU (le_refl i₀)
  have hc := ((h.curve hl hvar (by omega : b₀<2130706433) hs hb hw hr (by omega) (by omega)).restrict hP)
  have hbase := hP (Ideal.mem_span_singleton_self R)
  rw [←load_incident]
  by_cases hh : Cap (load P U j₀ (fun _ => 1)) 2 (A*M)
  · exact cap_mono hh (fun _ => le_rfl) (mul_le_mul_of_nonneg_right hdirect hm₀)
  have he : Heavy B₀ P U j₀ s v₀ 6 C₀ 49584 :=
    ⟨hprime,hdim,hv,hs.pos,hs.horizontal,hs.vertical,hC,hc,fun h₀ =>
      hh (cap_mono h₀ (fun _ => le_rfl) (mul_le_mul_of_nonneg_right ha' hm₀))⟩
  have htop (i : Coord) (hi' : i₀ < i) : MvPolynomial.X i ∈ P := by
    apply he.contains (hs.ordinary_charge _) (t:=1) (by decide)
    · rw [totalDegree_X];omega
    intro z hu
    rw [thick_one,aeval_eq_eval,eval_X,hz _ (hU hu) _ hi']
  have h₃ := htop 3 hi
  have ha₂ : active R 2 := fun a ha' => (ha _ ha').trans (by omega)
  have hi₂ : i₀ = 2 := by
    by_contra hne
    have hh' : i₀ < 2 := by omega
    have hm' := Plane.divisible hprime hdim h₃ hm.prime hbase ha₂ (htop 2 hh')
      (by simp [active])
    obtain ⟨F,hf⟩ := Ideal.mem_span_singleton.mp hm'
    have hh'' := congrArg (pderiv 2) hf
    rw [pderiv_X_self,pderiv_mul,ha.silent hh',zero_mul,zero_add] at hh''
    exact hm.prime.not_isUnit (isUnit_of_dvd_one ⟨_,hh''⟩)
  subst i₀
  have hsep : pderiv 2 R ∉ P := fun h' =>
    partial_out (active_partial (hl.ordinary.trans_lt (by omega : b₀ < 2130706433)) hvar)
      (Plane.divisible hprime hdim h₃ hm.prime hbase ha₂ h' (active_pd ha₂))
  let S := U.filter (fun z => eval (j₀ z) (pderiv 2 R) ≠ 0)
  have hS : S ⊆ U := filter_subset _ _
  have hcap : Cap (load P S j₀ (fun _ => 1)) 2 (A*M) := by
    by_contra h'
    have he' : Heavy B₀ P S j₀ s v₀ 6 C₀ 49584 :=
      ⟨hprime,hdim,fun z hu => hv z (hS hu),hs.pos,hs.horizontal,hs.vertical,hC,hc.sub hS,fun h₀ =>
        h' (cap_mono h₀ (fun _ => le_rfl) (mul_le_mul_of_nonneg_right ha' hm₀))⟩
    have hj' := h.sub hS le_rfl
    have hreg (z : K) (hu : z ∈ S) : (planeMotion d R).Regular d (j₀ z) := by
      have hm' : eval (j₀ z) R = 0 := by
        rw [←aeval_eq_eval];exact hv z (hS hu) _ hbase
      have heq : freeze 2 (j₀ z) = j₀ z := by
        funext i
        unfold freeze
        split
        · rfl
        exact (hz _ (hU (hS hu)) _ (by omega)).symm
      have ha' := (hj'.aligned z hu).regular ha hm' (mem_filter.mp hu).2
      rwa [heq] at ha'
    have h₁ : (planeMotion d R).Small B₀.S s := by
      rw [hs.first];exact hl.first hs.ordinary hb
    have h₂ : (planeMotion d R).Small B₀.T v₀ := by
      rw [hs.second];exact hl.second hw
    have htan := Plane.tangent (d:=d) hprime hdim h₃ hm.prime hbase ha
    obtain ⟨κ',hι⟩ := hd.inclusion
    have hwidth : 6*v₀ ≤ B₀.a := hs.vertical.trans hm.room.flat.le
    have hneq : (planeMotion d R).check d b ι (ν Polynomial.X) n r.x ∉ P := by
      intro hsing
      have hg : PlaneStable P S b ι (ν Polynomial.X) d j₀ n r B₀ 6 s v₀ R 49584 :=
        ⟨he',hj',h₃,hbase,hsep,hreg,h₁,h₂,htan,hsing⟩
      refine hg.closed le_rfl hι hd.deriv hd.char hr (by omega) hd.upper hs.index (by decide)
        (by decide) hs.second ?_ hs.vertical hR
        (chart_two hbase hR hm.prime (outside hm.prime (ha.silent (by decide))) h₃
          (Or.inl (Plane.short_top k)))
      intro i
      rw [hs.first,mul_one]
      exact hwidth
    apply hneq
    by_cases hsp : 96 ≤ s ∧ 96 ≤ v₀ ∧ s ≤ 438
    · have hc₂ := Trace.flat_rate hj' hs hι hd.deriv hd.char hr (by omega) hd.upper (by decide)
        (by decide) hwidth hsp.1 hsp.2.1 hsp.2.2 hprime hdim h₃ htan h₁ h₂ hreg hbase hm.prime
        (hm.law.ordinary.trans hdeg) hR ha (fun z hz => (mem_filter.mp hz).2) hneq
      have hm' : (79256/(6:ℚ))*(r.surface/6) ≤ A := by
        rw [show A = (5967818288:ℚ)/6^2 from if_pos hsp]
        linarith only [show (r.surface:ℚ) ≤ 75298 by exact_mod_cast hr.ceiling]
      have heavy : Heavy B₀ P S j₀ s v₀ 6 (79256/(6:ℚ)) r.surface :=
        ⟨hprime,hdim,fun z hu => hv z (hS hu),hs.pos,hs.horizontal,hs.vertical,
          by norm_num,hc₂,fun h₀ => h' (cap_mono h₀ (fun _ => le_rfl)
            (mul_le_mul_of_nonneg_right hm' hm₀))⟩
      exact heavy.singular hr (by omega) hj' hreg rfl h₁ h₂
    rw [show A = C₀*((r.surface:ℚ)/6) from if_neg hsp] at h'
    have heavy : Heavy B₀ P S j₀ s v₀ 6 C₀ r.surface :=
      ⟨hprime,hdim,fun z hu => hv z (hS hu),hs.pos,hs.horizontal,hs.vertical,hC,hc.sub hS,h'⟩
    exact heavy.singular hr (by omega) hj' hreg rfl h₁ h₂
  have he' := hc.discard (d:=2) hC (by decide) le_rfl hprime hdim hsep
    (hl.allowed hs hb hw) (a:=A) hcap
  exact cap_mono he' (fun _ => le_rfl) (mul_le_mul_of_nonneg_right hent hm₀)

theorem Model.thin
    (hm : Model B₀ R b₀ u₀)
    (hj : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (hr : r.Valid b.d) (hd : PhysicalBase k d ι n) (hR : ShortEq k R)
    (hvar : i₀ ∈ R.vars) (ha : active R i₀) (hi : i₀ < 3)
    (ht : T.Nonempty) (he : ∀ z ∈ T,eval (j₀ z) R = 0)
    (hs : Speeds B₀ 6 s v₀) (hb : 2*(b₀-1) ≤ s) (hw : 2*(u₀-i₀.val)+1 ≤ v₀)
    (hdeg : b₀ ≤ 275) :
    (T.card:ℚ) ≤ ((planeFee s v₀:ℚ)/(6:ℚ)^2) * mixed B₀.a B₀.b b₀ u₀ 1 3 := by
  have hn := hd.length
  have h₀ := frozen hj i₀
  have hl : Law R i₀ b₀ u₀ := ⟨hm.law.ordinary,hm.law.index,ha⟩
  have hc := hr.bounds.2.2.2.1
  have hβ := hr.bounds.2.2.2.2.2.2.2.2.2.1
  have hchar : b₀ < 2130706433 := by omega
  have hscene : B₀.Scene R T (freeze i₀ ∘ j₀) (fun _ => 1)
      (((planeFee s v₀:ℚ)/(6:ℚ)^2)) ((r.c+1:ℚ)/6) := by
    refine ⟨hm.prime,hm.room.toStandard,?_,?_,?_,?_,by have := planeFee_pos s v₀; positivity,by positivity⟩
    · intro z hz
      rw [thick_one,aeval_eq_eval,Function.comp_apply,kept_value (kept_iff.mpr ha),he _ hz]
    · simpa using card_pos.mpr ht
    · exact thin_surface hm h₀ hr hd hvar ha hi
        (by intro z _ i hi'; simp [freeze,hi'.not_ge]) hs hb hw hdeg hR
    simpa only [Nat.cast_ofNat] using h₀.curve hl hvar hchar hs hb hw hr (by omega) (by omega)
  have hf : MvPolynomial.X 3 ∈ B₀.frame E 1 3 := by
    rw [B₀.mem_frame,hs.first,hs.second]
    exact ⟨WeightCap.var _,WeightCap.var _⟩
  have hh := hm.portion_bound hscene (outside hm.prime (ha.silent hi)) hf
  simpa [freeze,hi.not_ge] using hh

end Census
end Aster71
end
end
end PlaneCap
end UnitPlaneCurve

section UnitScalar020
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
open Aster71 Aster71.Layers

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
    (hs : v₀ ≤ s) (hv : 25 ≤ v₀) (hs' : s ≤ 438) (hprice : 77750 ≤ Trace.slim s v₀)
    (hp : G.IsPrime) (hd : dim G = 2) (htop : MvPolynomial.X 3 ∈ G)
    (ht : Tangent ((planeMotion d R).differential d) G)
    (h₁ : (planeMotion d R).Small B₀.S s) (h₂ : (planeMotion d R).Small B₀.T v₀)
    (hreg : ∀ z ∈ T, (planeMotion d R).Regular d (j₀ z))
    (hR : R ∈ G) (hpR : Prime R) (hdeg : R.totalDegree ≤ 240)
    (hRk : ShortEq k R) (hact : active R 2) (hneq : ∀ z ∈ T, eval (j₀ z) (pderiv 2 R) ≠ 0)
    (hcheck : (planeMotion d R).check d b ι (ν Polynomial.X) n r.x ∉ G) :
    RateCap (B₀.chart E) G T j₀ (fun _ => 1) 1 ((Trace.slim s v₀)/(l:ℚ)) := by
  have ho : MvPolynomial.X 3 ∉ Ideal.span {R} := Census.outside hpR (hact.silent (by decide))
  have hg : affineDegree G ≤ 1800000 := by
    refine (Trace.joint_degree hd hpR hR ho htop).trans ?_
    rw [totalDegree_X,Nat.cast_one,mul_one]
    exact_mod_cast (show R.totalDegree ≤ 1800000 by omega)
  intro D hle hprime hdim
  let U₁ := incident D T j₀
  have hY : U₁ ⊆ T := incident_sub
  have hj := hjet.sub hY (le_refl 2)
  rw [←load_incident]
  by_contra hex
  have h : Trace B₀ D U₁ j₀ l s v₀ (Trace.slim s v₀) :=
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
  obtain ⟨hc,hc'⟩ := h.slim_long hj rfl hreg' h₁ h₂ hr (by omega) hr.ceiling hs hv (by omega) hl hp hd (hg.trans (by decide)) hle
    ht MvPolynomial.prime_X htop (by simp) (by simp) htop hpd hcheck
  refine h.plane_closed hprice hj (hle htop) (hle hR) hrd hreg' h₂ hc' hc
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
end UnitScalar020
