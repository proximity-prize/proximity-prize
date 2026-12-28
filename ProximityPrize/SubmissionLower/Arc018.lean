import ProximityPrize.SubmissionLower.Arc017
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import ProximityPrize.SubmissionLower.Arc013
import ProximityPrize.SubmissionLower.SurfaceElim
import ProximityPrize.SubmissionLower.Arc015

set_option linter.all false
set_option Elab.async false

section UnitArc018
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterCensusModel71 -/
section
/-! A prime scalar equation of two known degrees has explicit
volume and mixed costs for every box displacement. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical

local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}

variable {E : Type} [Field E] {H : MvPolynomial Coord E}
open Koala73.Loom

structure Model (B : Box Coord) (H : MvPolynomial Coord E) (b u : ℕ) : Prop where
  room : Room B
  prime : Prime H
  degree : weightedTotalDegree B.S H = b
  index : weightedTotalDegree B.T H = u

namespace Model
variable (h : Model B H b u)
include h

theorem frame : H ∈ B.frame E b u :=
  B.mem_frame.mpr ⟨cap_equiv.mp h.degree.le,cap_equiv.mp h.index.le⟩

theorem size (hb : b ≤ a) (hu : u ≤ w) :
    (B.size (Ideal.span {H}) a w:ℚ) =
      (B.count a w:ℚ) - B.count (a-b) (w-u) := by
  have hp := B.size_principal h.prime.ne_zero h.degree h.index (a-b) (w-u)
  rw [Nat.add_sub_of_le hb,Nat.add_sub_of_le hu] at hp
  rw [eq_sub_iff_add_eq]
  exact_mod_cast hp

theorem cubic (a w : ℕ) :
    Cubic (fun n => (B.size (Ideal.span {H}) (B.a*n+a) (B.b*n+w):ℚ))
      (volume B.a B.b b u/6) (mixed B.a B.b b u a w/2 + part B.a B.b b u) := by
  let r := w%6
  let t := (w+5*u)%6
  refine ⟨part1 B.a B.b a w r-part1 B.a B.b ((a:ℚ)-b) ((w:ℚ)-u) t,
    portion a w r - portion ((a:ℚ)-b) ((w:ℚ)-u) t,?_⟩
  filter_upwards [h.room.fit w b u] with n hn
  have hb : b ≤ B.a*n+a := by omega
  have hu : u ≤ B.b*n+w := by omega
  have hk : 6 ∣ B.b*n := dvd_mul_of_dvd_left h.room.even n
  have he : (B.b*n+w)%6=r := by
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hk,zero_add,Nat.mod_mod]
  rw [h.size hb hu,count h.room.toStandard (by omega),count h.room.toStandard (by omega),
    he,sub_mod hk hu,Nat.cast_sub hb,Nat.cast_sub hu,Nat.cast_add,Nat.cast_add,Nat.cast_mul,
    Nat.cast_mul]
  exact expand_diff B.a B.b b u a w n r t

theorem leading : coeff (B.chart E) (Ideal.span {H}) 3 = volume B.a B.b b u / 6 := by
  apply (B.ray (hyper_dim h.prime).le).eq (h.cubic 0 0).leading
  simp [Box.onRay]

theorem cost (a w : ℕ) :
    Box.Mixed B (Ideal.span {H}) a w (mixed B.a B.b b u a w / 2) := by
  intro n
  have hd := (h.cubic (n*a) (n*w)).diff (h.cubic 0 0)
  have he : mixed B.a B.b b u (↑(n*a)) (↑(n*w))/2 + part B.a B.b b u -
      (mixed B.a B.b b u (↑(0:ℕ)) (↑(0:ℕ))/2 + part B.a B.b b u) =
       n*(mixed B.a B.b b u a w /2) := by
    unfold mixed
    push_cast
    ring
  rw [he] at hd
  exact hd.replace (by simp [Box.rise])

end Model
end Aster71.Census
end
end

/- AsterModelCount71 -/
section
/-! A scalar model gives the count on a proper auxiliary cut,
including the singular part discarded by the linear graph. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical

local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}

variable {E J : Type} [Field E] {F H : MvPolynomial Coord E}
  {T : Finset J} {x : J → Coord → E} {A C : ℚ}

namespace Model
variable (h : Model B H b u)
include h

theorem law : Law H 3 b u := by
  obtain ⟨h₁,h₂⟩ := B.mem_frame.mp h.frame
  rw [h.room.first] at h₁
  rw [h.room.second] at h₂
  exact ⟨total_of_cap h₁,h₂,fun i _ => by fin_cases i <;> decide⟩

theorem portion_bound (hs : B.Scene H T x (fun _ => 1) A C)
    (hf : F ∉ Ideal.span {H}) (ht : F ∈ B.frame E a w) :
    ((T.filter (fun z => eval (x z) F = 0)).card:ℚ) ≤
      A * mixed B.a B.b b u a w := by
  let j : J → ℕ := fun z => if eval (x z) F = 0 then 1 else 0
  have h₀ : ∀ z ∈ T,F ∈ Ideal.span {H} ⊔ thick (x z) (j z) := by
    intro z _
    apply Ideal.mem_sup_right
    unfold j
    split
    · rw [thick_one,aeval_eq_eval];assumption
    exact in_thick.mpr (fun _ h₀ => by omega)
  have hh := hs.proper hf ht (h.cost a w) h₀
  have he : (∑ z ∈ T,j z*1:ℕ) = (T.filter (fun z => eval (x z) F = 0)).card := by
    simp [j,sum_boole]
  rw [he] at hh
  linarith only [hh]

theorem derivative_bound (hs : B.Scene H T x (fun _ => 1) A C)
    (hd : pderiv 3 H ≠ 0) :
    ((T.filter (fun z => eval (x z) (pderiv 3 H) = 0)).card:ℚ) ≤
      A * mixed B.a B.b b u b u := by
  have hf := B.mem_frame.mp h.frame
  exact h.portion_bound hs (partial_out hd)
    (B.mem_frame.mpr ⟨(hf.1.pd 3).mono (Nat.sub_le ..),(hf.2.pd 3).mono (Nat.sub_le ..)⟩)

end Model
end Aster71.Census
end
end

/- AsterGraphTotal71 -/
section
/-! Linear scalar laws of index at most five. Graph regular samples
and add back the zeros of the denominator using the scalar surface estimate. -/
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

namespace Census.Model
open MvPolynomial
variable {a₀ c₀ : ℚ}

theorem graph_count [CharP E 2130706433]
    (hm : Model B₀ R y (v₀+2))
    (hp : PhysicalBase k d ι n)
    (hj : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (hr : r.Valid b.d) (hsc : B₀.Scene R T j₀ (fun _ => 1) a₀ c₀)
    (hs : s ≤ 19) (hv : 0 < v₀) (hv' : v₀ ≤ 3) (hy : y ≤ s+1) (hw : v₀ ≤ s)
    (hd : pderiv 3 R ≠ 0) (hshort : ShortEq k R)
    (h₁ : firstCost s v₀ ≤ e)
    (h₂ : pderiv 2 (pderiv 3 R) ≠ 0 → 3 ≤ v₀ → secondCost s v₀ ≤ e) :
    (T.card:ℚ) ≤ 565000000000000*e + a₀*mixed B₀.a B₀.b y (↑(v₀+2:ℕ)) y (↑(v₀+2:ℕ)) := by
  obtain ⟨G,rfl,hb⟩ := graph_decomp hm.law hv hv' hw hy
  let p := fun z => eval (j₀ z) (pderiv 3 G.law) = 0
  have hh : ∀ z ∈ T.filter (fun z => ¬p z),eval (j₀ z) G.law = 0 := by
    intro z hz
    simpa only [thick_one,aeval_eq_eval] using hsc.orders z (mem_filter.mp hz).1
  have ha : ∀ z ∈ T.filter (fun z => ¬p z),eval (j₀ z) G.A ≠ 0 := by
    intro z hz
    rw [←G.pd_law]
    exact (mem_filter.mp hz).2
  have hh' : G.a ≠ 0 → 3 ≤ v₀ → secondCost s v₀ ≤ e := by
    rw [G.pd_law] at h₂
    exact h₂
  have hg := Graph.regular_count hp (hj.sub (filter_subset _ _) le_rfl)
    hr hb hs (by omega) hh ha hshort h₁ hh'
  have hc := hm.derivative_bound hsc hd
  rw [←card_filter_add_card_filter_not p,Nat.cast_add,add_comm]
  exact add_le_add hg hc

end Census.Model
end Aster71
end
end

/- AsterPoleHigh71 -/
section
/-! Extra two-dimensional rate for a short regular scalar hypersurface
of derivative index six through eight. -/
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

open MvPolynomial
variable {b₀ w₀ : ℕ}

theorem Rate.Valid.pole_bound (h : r.Valid b.d) :
    ((r.c+1:ℚ)/l)*((↑(r.surface+1190:ℕ):ℚ)/l) ≤ (89000:ℚ)^2/(l:ℚ)^2 := by
  rw [div_mul_div_comm,pow_two (l:ℚ)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast h.pole_product

theorem Rate.Valid.pole_check (h : r.Valid b.d) :
    r.wt b.d + 21000000 ≤ (r.x-18768)*(r.surface+1190) := by
  exact h.fresh_cost

theorem Rate.Valid.pole_deg (h : r.Valid b.d) (hs : s ≤ 38) :
    r.wt b.d * s ≤ (37236*37236+2*37236)*38 := by
  have hx := h.bounds.2.2.1
  exact Nat.mul_le_mul ((Nat.sub_le _ _).trans
    (Nat.add_le_add (Nat.mul_le_mul hx hx) (Nat.mul_le_mul_left _ hx))) hs

theorem Heavy.weaker {c : ℚ} (h : Heavy B₀ D T j₀ s v₀ l c (r.surface+1190)) :
    Heavy B₀ D T j₀ s v₀ l c r.surface := by
  refine ⟨h.prime,h.dim_eq,h.sites,h.scale,h.left,h.right,h.pos,h.curves,?_⟩
  intro h'
  apply h.excess
  exact cap_mono h' (fun _ => le_rfl) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (Nat.le_add_right _ _)) (by positivity)) h.pos) (coeff_nonneg h.dim_eq.le))

theorem Heavy.pole [CharP E 2130706433]
    (h : Heavy B₀ D T j₀ s v₀ l ((r.c+1:ℚ)/l) (r.surface+1190))
    (hr : r.Valid b.d) (hn : 2*r.x ≤ n)
    (hJ : JetData f ι u d j₀ T 3 n)
    (hm : ∀ z ∈ T,(scalarMotion d R).Regular d (j₀ z))
    (hs : Speeds B₀ l s v₀) (h₁ : (scalarMotion d R).Small B₀.S s)
    (h₂ : (scalarMotion d R).Small B₀.T v₀)
    (hv : 7 ≤ v₀) (hs' : v₀ ≤ s) (hmax : s ≤ 38)
    (hR : R ∈ D) (hq : Prime R) (hdeg : R.totalDegree ≤ 20)
    (hsep : pderiv 3 R ∉ D)
    (hf : (scalarMotion d R).check d b ι u n r.x ∉ Ideal.span {R}) :
    Invariant D T b ι u d j₀ n r B₀ l s v₀ R := by
  let M₀ := scalarMotion d R
  let Q := M₀.check d b ι u n r.x
  obtain ⟨hb,hx,_,_,_,ht,_⟩ := hr.bounds
  have h' : b.d ≤ r.x := by omega
  have hfee : Tariff B₀ s v₀ Q (r.wt b.d) :=
    ⟨h₁.check _ _ _ _ h' hn,h₂.check _ _ _ _ h' hn⟩
  have hw : 18768 < r.x := by omega
  have he := hr.pole_check
  generalize hδ : (18768:ℕ) = δ₁ at hw he
  have hc := Motion.controlled h₁ h₂ hm
  have hQ : Still (M₀.differential d) D 21000000 Q := h.still hfee
    (t:=r.x-δ₁) (by omega) he (hJ.check hm rfl b hδ hw.le hn)
    (fun z hz => Tangent.thickened (hm z hz).velocity _) hc.deriv
  refine ⟨h.weaker,hJ,hR,hsep,hm,h₁,h₂,?_,hQ 0 (by decide)⟩
  have hzero : Tangent (M₀.differential d) (Ideal.span {R}) :=
    Tangent.principal (by unfold M₀;rw [scalar_fixed];exact Ideal.zero_mem _)
  have hT := hzero.inside ((Ideal.span_singleton_le_iff_mem _).mpr hR)
    (Ideal.mem_span_singleton_self R)
  by_cases hl : affineDegree D ≤ 50300
  · refine Tangent.low h.prime h.dim_eq hq hR hsep (hT 100)
      (p:=2130706433) (by decide) (by omega) ?_
    intro F hF hF'
    have hh : F.totalDegree ≤ 50300 := by exact_mod_cast hF'.trans hl
    have ht' : Tariff B₀ s v₀ F 25150 := by
      constructor
      · rw [hs.first]
        exact (WeightCap.of_total hh).mono (by omega)
      rw [hs.second]
      exact (weight_ordinary (k:=3) (fun i => by omega) _).mono (by omega)
    exact h.still ht' (t:=1) (by decide) (by omega)
      (fun z hz => thick_one.mpr (h.sites z hz _ hF)) hc.samples hc.deriv
  apply Tangent.test h.prime h.dim_eq hq hf (hT 21000000) hQ (p:=2130706433) (by decide)
  have hd : Q.totalDegree ≤ (37236*37236+2*37236)*38 := by
    have ht' := hfee.first
    rw [hs.first] at ht'
    exact (total_of_cap ht').trans (hr.pole_deg hmax)
  have hq' : (R.totalDegree:ℚ)*Q.totalDegree ≤ 20*((37236*37236+2*37236)*38) := by
    exact_mod_cast Nat.mul_le_mul hdeg hd
  change (R.totalDegree:ℚ)*Q.totalDegree < _
  norm_num
  linarith only [hq',hl]

end Aster71
end
end

/- AsterPoleAmbient71 -/
section
/-! The shifted determinant does not vanish identically on a small
hypersurface carrying a large regular sample. -/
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

open MvPolynomial
variable {b₀ w₀ : ℕ}

theorem JetData.ambient
    (h : JetData f ι (ν Polynomial.X) d j₀ T 3 n) (hb : PhysicalBase k d ι n)
    (hr : r.Valid b.d) (ht : 100000000000000000 ≤ T.card)
    (hq : Prime R) (hdeg : R.totalDegree ≤ 20) (hR : ShortEq k R)
    (hv : ∀ z ∈ T,eval (j₀ z) R = 0)
    (ha : ∀ z ∈ T,eval (j₀ z) (pderiv 3 R) ≠ 0)
    (hW : (scalarMotion d R).Small Fin.val v₀) (hv₀ : 0 < v₀) (hmax : v₀ ≤ 11) :
    (scalarMotion d R).check d b ι (ν Polynomial.X) n r.x ∉ Ideal.span {R} := by
  intro hc
  have hp := Ideal.isPrime_span_singleton_of_prime hq
  have hd : dim (Ideal.span {R}) = 3 := by
    have hh := natDegree_affineHilbertPolynomial_span_singleton_add_one hq.ne_zero hp.ne_top
    rw [Nat.card_eq_fintype_card,Fintype.card_fin] at hh
    exact Nat.succ.inj hh
  have hs (z : K) (hz : z ∈ T) : j₀ z ∈ zeroLocus E (Ideal.span {R}) := by
    intro F hF
    rw [aeval_eq_eval]
    exact (Ideal.span_singleton_le_iff_mem (RingHom.ker (eval (j₀ z)))).mpr (hv z hz) hF
  have hm (z : K) (hz : z ∈ T) : (scalarMotion d R).Regular d (j₀ z) :=
    (h.aligned z hz).full_regular (hv z hz) (ha z hz)
  have ht' : Tangent ((scalarMotion d R).differential d) (Ideal.span {R}) :=
    Tangent.principal (by rw [scalar_fixed];exact Ideal.zero_mem _)
  have hn := hb.length
  have hx := hr.bounds.2.2.1
  obtain ⟨F,inst,φ,he,⟨g⟩⟩ := h.assemble rfl hm hr (by omega) hp (by omega) hs ht'
    (by rw [scalar_rate,sub_self];exact Ideal.zero_mem _) hc
  letI := ((baseMap φ).comp (lifted E : k →+* E)).toAlgebra
  have hbase : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c := fun _ => rfl
  have hseen : ∀ z ∈ T,Sees φ (scalarMotion d R) g.deriv (j₀ z) := by
    intro z _ A _ _ e
    exact point_le fun i => e i (g.orbit.lower i)
  have hG : R ∈ RingHom.ker φ := he ▸ Ideal.mem_span_singleton_self R
  have hd' : dim (RingHom.ker φ) = 3 := he ▸ hd
  have hg := g.covered (lifted E) hbase h rfl hm hseen (by rwa [←he]) hx (by omega)
  let L := (affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
  have hl : 0 < L := leadingCoeff_affineHilbertPolynomial_pos (RingHom.ker_isPrime φ).ne_top
  obtain ⟨κ₀,hι⟩ := hb.inclusion
  have hu := g.scalar_rank (m:=2) hbase hι hb.deriv h.fresh hb.char hr (by omega) hb.upper
    hW (fun i hi => by omega) hv₀ hG hR (chart_three hG hR hq.ne_zero) hd'
    (e:=2*L) (by change L<2*L;linarith)
    (a:=15000000000*(v₀:ℚ)^2*L) (by
      push_cast
      norm_num
      linarith only [show 0 < (v₀:ℚ)^2*L by positivity])
  have hu' := hg.mass (RingHom.ker_isPrime φ) hd' (by decide)
    (fun z hz => ⟨0,regular_three (by rw [←he];exact hs z hz) hG (ha z hz)⟩) hu
    (b:=30000000000000*(v₀:ℚ)^2*L) (by
      norm_num [Nat.factorial]
      linarith only [show 0 < (v₀:ℚ)^2*L by positivity])
  rw [←he] at hu'
  have hh := cap_points (by simp) hs hu'
  have he' : (6:ℚ)*L = R.totalDegree := by
    have hh' := affineDegree_span_singleton hq.ne_zero
    rw [he,affineDegree,show (affineHilbertPolynomial (RingHom.ker φ)).natDegree = 3 from hd'] at hh'
    simpa [Nat.factorial,L] using hh'
  have ht'' : (100000000000000000:ℚ) ≤ T.card := by exact_mod_cast ht
  have hm' : (v₀:ℚ)^2*R.totalDegree ≤ 11^2*20 := by
    exact_mod_cast Nat.mul_le_mul (Nat.pow_le_pow_left hmax 2) hdeg
  rw [←he'] at hm'
  norm_num [Nat.factorial] at hh
  linarith only [ht'',hh,hm']

end Aster71
end
end

/- AsterPoleSurface71 -/
section
/-! Regular samples on a sufficiently populated hypersurface enjoy the
smaller square rate without a second physical equation. -/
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

open MvPolynomial
variable {b₀ w₀ : ℕ}

theorem JetData.pole_surface [CharP E 2130706433]
    (h : JetData f ι (ν Polynomial.X) d j₀ T 3 n) (hb : PhysicalBase k d ι n)
    (hr : r.Valid b.d) (ht : 100000000000000000 ≤ T.card)
    (hq : Prime R) (hR : ShortEq k R)
    (hv : ∀ z ∈ T,eval (j₀ z) R = 0)
    (ha : ∀ z ∈ T,eval (j₀ z) (pderiv 3 R) ≠ 0)
    (hs : Speeds B₀ l s v₀) (hl : l ≤ 49584) (h3 : 3 ∣ l)
    (hdeg : Law R 3 b₀ w₀) (hi : 3 ∈ R.vars) (hmax : b₀ ≤ 20)
    (hb₀ : 2*(b₀-1) ≤ s) (hw₀ : 2*(w₀-3)+1 ≤ v₀)
    (hv₀ : 7 ≤ v₀) (hv' : v₀ ≤ 11) (hs' : v₀ ≤ s) (hmax' : s ≤ 38) :
    RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _ => 1) 2 (89000^2/(l:ℚ)^2) := by
  obtain ⟨κ₀,hι⟩ := hb.inclusion
  have hf := h.ambient hb hr ht hq (hdeg.ordinary.trans hmax) hR hv ha
    (hdeg.second (d:=d) hw₀) hs.index hv'
  have h₁ : (scalarMotion d R).Small B₀.S s :=
    by rw [hs.first];exact hdeg.first hs.ordinary hb₀
  have h₂ : (scalarMotion d R).Small B₀.T v₀ :=
    by rw [hs.second];exact hdeg.second hw₀
  have hn := hb.length
  have hc := hr.bounds.2.2.2.1
  have hx := hr.bounds.2.2.1
  have ht' := hr.bounds.2.2.2.2.2.2.2.2.2.1
  have hcurve := h.curve hdeg hi (p:=2130706433) (by omega) hs hb₀ hw₀ hr (by omega) (by omega)
  refine RateCap.mono ?_ hr.pole_bound
  intro D hD hp hd
  rw [←load_incident]
  let U := incident D T j₀
  have hu : U ⊆ T := incident_sub
  have hsites (z : K) (hz : z ∈ U) : j₀ z ∈ zeroLocus E D := (mem_incident.mp hz).2
  have hreg (z : K) (hz : z ∈ U) : (scalarMotion d R).Regular d (j₀ z) :=
    (h.aligned z (hu hz)).full_regular (hv z (hu hz)) (ha z (hu hz))
  by_contra hh
  have hH : Heavy B₀ D U j₀ s v₀ l ((r.c+1:ℚ)/l) (r.surface+1190) :=
    ⟨hp,hd,hsites,hs.pos,hs.horizontal,hs.vertical,by positivity,
      (hcurve.restrict hD).sub hu,hh⟩
  have hD' := hD (Ideal.mem_span_singleton_self R)
  have hsep : pderiv 3 R ∉ D := by
    intro h'
    have he : U.card = 0 := card_eq_zero.mpr (eq_empty_of_forall_notMem
      (fun z hz => ha z (hu hz) (by rw [←aeval_eq_eval];exact hsites z hz _ h')))
    exact hh (load_unit hd (by rw [he,Nat.cast_zero];positivity))
  have hI := hH.pole hr (by omega) (h.sub hu (le_refl 3)) hreg hs h₁ h₂ hv₀ hs' hmax'
    hD' hq (hdeg.ordinary.trans hmax) hsep hf
  exact hI.closed hι hb.deriv hb.char hr (by omega) hb.upper hs.index hl h3 hs.second
    (fun i => by rw [hs.first,mul_one];exact (Nat.mul_le_mul_left _ hs').trans hs.horizontal)
    hs.vertical hR (chart_two hD' hR hq hf hI.singular (Or.inr rfl))

end Aster71
end
end

/- AsterBand71 -/
section
/-! The three scalar surface bounds with a common
scale. All are used with the same curve estimate. -/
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

structure Band (B : Box Coord) (R : MvPolynomial Coord E) (b u s v l : ℕ) : Prop extends
    Model B R b u where
  active : 3 ∈ R.vars
  small : b ≤ 247
  speed : Speeds B l s v
  scale : l ≤ 49584
  multiple : 3 ∣ l
  deg : 2*(b-1) ≤ s
  indexSpeed : 2*(u-3)+1 ≤ v

namespace Band
variable (h : Band B₀ R b₀ u₀ s v₀ l)
include h

theorem derivative : pderiv 3 R ≠ 0 :=
  active_partial (h.law.ordinary.trans_lt
    (show b₀ < 2130706433 by have := h.small;omega)) h.active

theorem curve (hr : r.Valid b.d) (hn : 1074472 ≤ n)
    (hj : JetData f ι u d j₀ T 3 n) :
    RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _ => 1) 1 (117445/(l:ℚ)) := by
  have hβ := hr.bounds.2.2.2.2.2.2.2.2.2.1
  have hc := hr.bounds.2.2.2.1
  have hb := h.small
  have hl := h.scale
  refine (hj.curve h.law h.active (p:=2130706433) (by omega) h.speed h.deg
    h.indexSpeed hr (by omega) (by omega)).mono ?_
  exact div_le_div_of_nonneg_right (by exact_mod_cast hr.bounds.2.2.2.2.1) (by positivity)

theorem scene (hr : r.Valid b.d) (hn : 1074472 ≤ n)
    (hj : JetData f ι u d j₀ T 3 n)
    (ho : ∀ z ∈ T,R ∈ thick (j₀ z) (w₀ z)) (hw : 0 < ∑ z ∈ T,w₀ z)
    (ha : 0 ≤ a₀)
    (hh : RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _ => 1) 2 (a₀/(l:ℚ)^2)) :
    B₀.Scene R T j₀ w₀ (a₀/(l:ℚ)^2) (117445/(l:ℚ)) :=
  ⟨h.prime,h.room.toStandard,ho,hw,hh,h.curve hr hn hj,by positivity,by positivity⟩

theorem ordinary (hr : r.Valid b.d) (hn : 1074472 ≤ n)
    (hj : JetData f ι u d j₀ T 3 n) :
    RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _ => 1) 2 (117445^2/(l:ℚ)^2) := by
  have hβ := hr.bounds.2.2.2.2.2.2.2.2.2.1
  have hc := hr.bounds.2.2.2.1
  have hb := h.small
  have hl := h.scale
  exact (hj.surface h.law h.active (p:=2130706433) (by omega) h.speed h.deg h.indexSpeed
    hr (by omega) (by omega)).mono (by rw [div_pow])

end Band
end Census
end Aster71
end
end

/- AsterProjected71 -/
section
/-! Project away the last coordinate by evaluating it at zero.
A linear cut recovers exactly the three-coordinate mixed cost. -/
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

omit [Infinite E] [CharP E 2130706433] in
theorem frozen (hj : JetData f ι u d j₀ T 3 n) (i : Coord) :
    JetData f ι u d (freeze i ∘ j₀) T i n := by
  have h₀ (z : K) : (freeze i ∘ j₀) z 0 = j₀ z 0 := by
    simp [freeze]
  refine ⟨hj.constant,hj.unit,hj.char,hj.fresh,hj.inside,?_,?_,?_⟩
  · simpa only [h₀] using hj.values
  · intro z hz
    rw [h₀,hj.init _ hz]
  intro z hz j hj'
  simp only [Function.comp_apply,freeze,ite_eq_left hj'.le,
    ite_eq_left (show (⟨j.val+1,by omega⟩ : Coord) ≤ i from hj')]
  exact hj.aligned _ hz _ (hj'.trans_le (by fin_cases i <;> decide))

omit [Infinite E] [CharP E 2130706433] in
theorem outside (hp : Prime R) (hr : pderiv 3 R = 0) :
    MvPolynomial.X 3 ∉ Ideal.span {R} := by
  intro h
  obtain ⟨F,he⟩ := Ideal.mem_span_singleton.mp h
  have h₀ := congrArg (pderiv 3) he
  rw [pderiv_X_self,pderiv_mul,hr,zero_mul,zero_add] at h₀
  exact hp.not_unit (isUnit_of_dvd_one ⟨_,h₀⟩)

theorem Model.projected
    (hm : Model B₀ R b₀ u₀)
    (hj : JetData f ι u d j₀ T 3 n)
    (hr : r.Valid b.d) (hn : 1074472 ≤ n)
    (hvar : i₀ ∈ R.vars) (ha : active R i₀) (hi : i₀ < 3)
    (ht : T.Nonempty) (he : ∀ z ∈ T,eval (j₀ z) R = 0)
    (hs : Speeds B₀ 6 s v₀) (hb : 2*(b₀-1) ≤ s) (hw : 2*(u₀-i₀.val)+1 ≤ v₀)
    (hdeg : b₀ ≤ 247) :
    (T.card:ℚ) ≤ (117445/6)^2 * mixed B₀.a B₀.b b₀ u₀ 1 3 := by
  have h₀ := frozen hj i₀
  have hl : Law R i₀ b₀ u₀ := ⟨hm.law.ordinary,hm.law.index,ha⟩
  have hc := hr.bounds.2.2.2.1
  have hβ := hr.bounds.2.2.2.2.2.2.2.2.2.1
  have hchar : b₀ < 2130706433 := by omega
  have hscene : B₀.Scene R T (freeze i₀ ∘ j₀) (fun _ => 1)
      ((117445/6)^2) ((r.c+1:ℚ)/6) := by
    refine ⟨hm.prime,hm.room.toStandard,?_,?_,?_,?_,by norm_num,by positivity⟩
    · intro z hz
      rw [thick_one,aeval_eq_eval,Function.comp_apply,kept_value (kept_iff.mpr ha),he _ hz]
    · simpa using card_pos.mpr ht
    · simpa only [Nat.cast_ofNat] using h₀.surface hl hvar hchar hs hb hw hr (by omega) (by omega)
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

/- AsterTypeCap71 -/
section
/-! Normalization of a prime scalar law, valid for every
admissible choice of the two caps. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Census
open Finset Filter MvPolynomial Koala73.Geometry Koala73.Geometry.Halyard71
open scoped Classical

local notation "Coord" => Fin 4
variable {B : Box Coord} {a b c d e i j k m n p q r s t u v w : ℕ}

variable {E : Type} [Field E] {H : MvPolynomial Coord E}
open Koala73.Loom

def idx (H : MvPolynomial Coord E) := weightedTotalDegree Fin.val H

theorem one_weight (H : MvPolynomial Coord E) :
    weightedTotalDegree (fun _ => 1) H = H.totalDegree :=
  le_antisymm (cap_equiv.mpr (WeightCap.of_total le_rfl))
    (total_of_cap (highest _ _))

theorem idx_le (H : MvPolynomial Coord E) : idx H ≤ 3*H.totalDegree := by
  apply cap_equiv.mpr
  intro z hz
  have he := le_totalDegree hz
  change z.degree ≤ H.totalDegree at he
  rw [Finsupp.degree_eq_weight_one,Finsupp.weight_eq_sum] at he
  rw [Finsupp.weight_eq_sum]
  refine (sum_le_sum (g:=fun j => 3*(z j • (1:ℕ))) (fun j _ => ?_)).trans ?_
  · simp only [smul_eq_mul,mul_one,mul_comm 3]
    exact Nat.mul_le_mul_left _ (show j.val ≤ 3 by omega)
  rw [←mul_sum]
  exact Nat.mul_le_mul_left _ he

structure TypeCap (H : MvPolynomial Coord E) (b u : ℕ) : Prop where
  prime : Prime H
  degree : H.totalDegree = b
  index : idx H = u

namespace TypeCap
variable (h : TypeCap H b u)
include h

theorem active_last : ∃ i ∈ H.vars, active H i := by
  have hn := has_variable (Ideal.isPrime_span_singleton_of_prime h.prime).ne_top
    (Ideal.mem_span_singleton_self H) h.prime.ne_zero
  exact ⟨_,max'_mem _ hn,fun _ hi => le_max' _ _ hi⟩

theorem index_le : u ≤ 3*b := by rw [←h.degree,←h.index];exact idx_le H

theorem degree_pos : 0 < b := by
  obtain ⟨i,hi,_⟩ := h.active_last
  obtain ⟨x,hx,hx'⟩ := coord_term hi
  obtain ⟨y,rfl⟩ := lower_term hx'
  have he := le_totalDegree hx
  change Finsupp.degree (y+Finsupp.single i 1) ≤ H.totalDegree at he
  rw [map_add,Finsupp.degree_single,h.degree] at he
  omega

theorem mem_index {j : Coord} (hj : j ∈ H.vars) : j.val ≤ u := by
  obtain ⟨x,hx,hx'⟩ := coord_term hj
  obtain ⟨y,rfl⟩ := lower_term hx'
  have he := (highest Fin.val H) _ hx
  rw [map_add,Finsupp.weight_single,one_smul,←idx,h.index] at he
  omega

theorem model (hB : Room B) : Model B H b u :=
  ⟨hB,h.prime,by rw [hB.first,one_weight,h.degree],by rw [hB.second];exact h.index⟩

theorem variable_pos (hu : 0 < u) {i : Coord} (hi : active H i) : 0 < i.val := by
  by_contra hh
  have he : WeightCap Fin.val 0 H := by
    intro z hz
    rw [Finsupp.weight_eq_sum]
    exact (sum_eq_zero fun j _ => by
      by_cases h₀ : z j = 0
      · simp [h₀]
      have hj := hi j ((mem_vars_iff_mem_support j).mpr ⟨z,hz,Finsupp.mem_support_iff.mpr h₀⟩)
      rw [show j.val=0 by omega,smul_zero]).le
  exact hu.not_ge (h.index.symm.trans_le (cap_equiv.mpr he))

theorem single {J : Type} {T : Finset J} {x : J → Coord → E}
    (hu : u = 0) (hi : Set.InjOn (fun z => x z 0) (T : Set J))
    (he : ∀ z ∈ T,eval (x z) H = 0) : T.card ≤ b := by
  refine (value_bound (i:=0) (fun j hj => ?_) h.prime.ne_zero hi he).trans_eq h.degree
  have := h.mem_index hj
  exact Fin.ext (show j.val=0 by omega)

end TypeCap
end Aster71.Census
end
end

/- AsterTwist71 -/
section
/-! Coefficient transport, descent of fixed elements and normalized divisors over a Galois extension. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Factors
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical
local notation "Coord" => Fin 4

variable {E L : Type} [Field E] [Field L] [Algebra E L] [IsGalois E L]
  {H D : MvPolynomial Coord E}
  {F G P Q : MvPolynomial Coord L} {x : Coord → E}
  {a : Coord →₀ ℕ} {b u n m : ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L

def twist (g : Aut) := MvPolynomial.mapEquiv Coord g.toRingEquiv

theorem twist_base (g : Aut) (H : MvPolynomial Coord E) : twist g (ρ H) = ρ H := by
  ext a
  unfold twist
  rw [mapEquiv_apply,coeff_map,coeff_map]
  exact g.commutes _

theorem twist_comp (g h : Aut) (P : MvPolynomial Coord L) :
    twist g (twist h P) = twist (h.trans g) P := by
  ext a
  simp only [twist,mapEquiv_apply,coeff_map]
  rfl

theorem twist_refl (P : MvPolynomial Coord L) : twist (AlgEquiv.refl : Aut) P = P := by
  ext a
  rw [twist,mapEquiv_apply,coeff_map]
  rfl

theorem fixed (h : ∀ g : Aut,twist g P = P) :
    ∃ R : MvPolynomial Coord E,ρ R = P := by
  rw [←Set.mem_range,mem_range_map_iff_coeffs_subset]
  intro c hc
  obtain ⟨i,_,rfl⟩ := mem_coeffs_iff.mp hc
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed (k:=E) (P.coeff i)).mpr
  intro g
  have ht := congrArg (fun F : MvPolynomial Coord L => F.coeff i) (h g)
  simp only [twist,mapEquiv_apply,coeff_map] at ht
  exact ht

theorem normalize (hn : P ≠ 0) :
    ∃ Q : MvPolynomial Coord L, Associated P Q ∧ ∃ a,Q.coeff a = 1 := by
  obtain ⟨a,ha⟩ := support_nonempty.mpr hn
  have he := mem_support_iff.mp ha
  have hu := (isUnit_iff_ne_zero.mpr (inv_ne_zero he)).map (MvPolynomial.C (σ:=Coord))
  exact ⟨P * MvPolynomial.C (P.coeff a)⁻¹,⟨hu.unit,rfl⟩,a,by
    rw [mul_comm,coeff_C_mul,inv_mul_cancel₀ he]⟩

theorem normalized_eq (hp : P.coeff a = 1) (hq : Q.coeff a = 1)
    (h : Associated P Q) : P = Q := by
  obtain ⟨v,rfl⟩ := h
  obtain ⟨c,_,hc⟩ := isUnit_iff_eq_C_of_isReduced.mp v.isUnit
  rw [hc,mul_comm,coeff_C_mul,hp,mul_one] at hq
  rw [hc,hq,map_one,mul_one]

theorem fixed_divisor (hp : P.coeff a = 1) (h : ∀ g : Aut, Associated P (twist g P)) :
    ∃ R : MvPolynomial Coord E,ρ R = P := by
  apply fixed
  intro g
  refine (normalized_eq hp ?_ (h g)).symm
  rw [twist,mapEquiv_apply,coeff_map,hp,map_one]

end Aster71.Factors
end
end

/- AsterOrbitHull71 -/
section
/-! Descend the least common multiple of the conjugates. Its existence follows by minimizing total degree, without an orbit enumeration. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Factors
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical
local notation "Coord" => Fin 4

variable {E L : Type} [Field E] [Field L] [Algebra E L] [IsGalois E L]
  {H D : MvPolynomial Coord E}
  {F G P Q : MvPolynomial Coord L} {x : Coord → E}
  {a : Coord →₀ ℕ} {b u n m : ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L

def Covers (E : Type) [Field E] [Algebra E L] (P F : MvPolynomial Coord L) :=
  ∀ g : L ≃ₐ[E] L,twist g P ∣ F

theorem Covers.base (h : P ∣ ρ H) : Covers E P (ρ H) := by
  intro g
  simpa only [twist_base] using map_dvd (twist g) h

theorem Covers.move (h : Covers E P F) (g : Aut) : Covers E P (twist g F) := by
  intro t
  have hh := map_dvd (twist g) (h (t.trans g.symm))
  rw [twist_comp,show (t.trans g.symm).trans g = t by ext x;simp] at hh
  exact hh

theorem Covers.left (h : Covers E P F) : P ∣ F := by
  simpa only [twist_refl] using h (AlgEquiv.refl : Aut)

theorem equal_degree (h : F ∣ G) (hn : G ≠ 0) (he : G.totalDegree ≤ F.totalDegree) :
    Associated F G := by
  obtain ⟨R,rfl⟩ := h
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at he
  have ht := totalDegree_eq_zero_iff_eq_C.mp (show R.totalDegree=0 by omega)
  have h₀ : R.coeff 0 ≠ 0 := by
    intro hx
    rw [hx,map_zero] at ht
    exact hn (by rw [ht,mul_zero])
  have hu := isUnit_iff_eq_C_of_isReduced.mpr ⟨_,isUnit_iff_ne_zero.mpr h₀,ht⟩
  exact ⟨hu.unit,rfl⟩

theorem Covers.minimal (h : Covers E P F) (hf : F ≠ 0) :
    ∃ Q : MvPolynomial Coord L,Q ≠ 0 ∧ Covers E P Q ∧
      ∀ G,Covers E P G → Q ∣ G := by
  letI : GCDMonoid (MvPolynomial Coord L) := UniqueFactorizationMonoid.toGCDMonoid _
  let W (n : ℕ) := ∃ Q : MvPolynomial Coord L,Q ≠ 0 ∧ Covers E P Q ∧ Q.totalDegree = n
  have hx : ∃ n,W n := ⟨_,F,hf,h,rfl⟩
  obtain ⟨Q,hQ,hc,hd⟩ := Nat.find_spec hx
  refine ⟨Q,hQ,hc,fun G hg => ?_⟩
  have hu := gcd_dvd_left Q G
  have hv := gcd_dvd_right Q G
  have hn := ne_zero_of_dvd_ne_zero hQ hu
  have hw : Covers E P (gcd Q G) := fun g => dvd_gcd (hc g) (hg g)
  have hz : Q.totalDegree ≤ (gcd Q G).totalDegree := hd.le.trans
    (Nat.find_min' hx ⟨_,hn,hw,rfl⟩)
  exact (equal_degree hu hQ hz).dvd'.trans hv

theorem Covers.descend (h : Covers E P F) (hf : F ≠ 0) :
    ∃ R : MvPolynomial Coord E, Covers E P (ρ R) ∧
      ∀ G,Covers E P G → ρ R ∣ G := by
  obtain ⟨Q,hQ,hc,hv⟩ := h.minimal hf
  obtain ⟨M,hm,a,ha⟩ := normalize hQ
  have hm' : Covers E P M := fun g => (hc g).trans hm.dvd
  have hs (G) (hg : Covers E P G) : M ∣ G := hm.dvd'.trans (hv G hg)
  have hh (g : Aut) : Associated M (twist g M) := by
    refine associated_of_dvd_dvd (hs _ (hm'.move g)) ?_
    have hh := map_dvd (twist g) (hs _ (hm'.move g.symm))
    rwa [twist_comp,show g.symm.trans g = (AlgEquiv.refl : Aut) by ext x;simp,twist_refl] at hh
  obtain ⟨R,rfl⟩ := fixed_divisor ha hh
  exact ⟨R,hm',hs⟩

end Aster71.Factors
end
end

/- AsterSingleOrbit71 -/
section
/-! A base prime is the least common multiple of the conjugates of any one of its factors. Every factor lies in that same orbit. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Factors
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical
local notation "Coord" => Fin 4

variable {E L : Type} [Field E] [Field L] [Algebra E L] [IsGalois E L]
  {H D : MvPolynomial Coord E}
  {F G P Q : MvPolynomial Coord L} {x : Coord → E}
  {a : Coord →₀ ℕ} {b u n m : ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L

theorem reflect_dvd (h : ρ D ∣ ρ H) : D ∣ H := by
  by_cases hd : D = 0
  · rw [hd,map_zero,zero_dvd_iff] at h
    have h₀ := (map_eq_zero_iff _ (MvPolynomial.map_injective _ (algebraMap E L).injective)).mp h
    exact h₀.symm ▸ dvd_zero _
  obtain ⟨Q,hq⟩ := h
  have hn : ρ D ≠ 0 :=
    (map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap E L).injective)).mpr hd
  have ht (g : Aut) : twist g Q = Q := by
    have he := congrArg (twist g) hq
    rw [twist_base,map_mul,twist_base,hq] at he
    exact (mul_left_cancel₀ hn he).symm
  obtain ⟨R,rfl⟩ := fixed ht
  rw [←map_mul] at hq
  exact ⟨R,MvPolynomial.map_injective _ (algebraMap E L).injective hq⟩

theorem all_conjugates (hH : Prime H) (hp : Prime P) (hd : P ∣ ρ H)
    (hf : Covers E P F) : ρ H ∣ F := by
  have hn := (map_ne_zero_iff (ρ) (MvPolynomial.map_injective _ (algebraMap E L).injective)).mpr
    hH.ne_zero
  obtain ⟨R,hc,hm⟩ := (Covers.base hd).descend hn
  have hu : ¬ IsUnit R := fun hh => hp.not_isUnit (isUnit_of_dvd_unit hc.left (hh.map ρ))
  have hd' := reflect_dvd (hm _ (Covers.base hd))
  have he := (hH.irreducible.dvd_iff.mp hd').resolve_left hu
  exact (map_dvd ρ he.dvd).trans (hm _ hf)

theorem transitive (hH : Prime H) (hp : Prime P) (hd : P ∣ ρ H)
    (hq : Prime Q) (hq' : Q ∣ ρ H) : ∃ g : Aut,Associated (twist g P) Q := by
  obtain ⟨R,hr⟩ := hq'
  have hn := (map_ne_zero_iff (ρ) (MvPolynomial.map_injective _ (algebraMap E L).injective)).mpr
    hH.ne_zero
  have hR : R ≠ 0 := right_ne_zero_of_mul (hr ▸ hn)
  by_contra! ht
  have hc : Covers E P R := by
    intro g
    have hg : Prime (twist g P) := (MulEquiv.prime_iff _).mpr hp
    have hh := Covers.base hd g
    rw [hr] at hh
    exact (hg.dvd_or_dvd hh).resolve_left (fun h' => ht g (hg.associated_of_dvd hq h'))
  have hl := all_conjugates hH hp hd hc
  obtain ⟨W,hw⟩ := hl
  rw [hr,mul_comm Q,mul_assoc] at hw
  exact hq.not_isUnit (isUnit_of_dvd_one ⟨W,mul_left_cancel₀ hR ((mul_one R).trans hw)⟩)

theorem moved (hH : Prime H) (hp : Prime P) (hd : P ∣ ρ H) (hn : ¬Prime (ρ H)) :
    ∃ g : Aut,¬ P ∣ twist g P := by
  by_contra! ht
  have hc : Covers E P P := fun g =>
    (hp.associated_of_dvd ((MulEquiv.prime_iff _).mpr hp) (ht g)).dvd'
  exact hn ((associated_of_dvd_dvd hd (all_conjugates hH hp hd hc)).prime hp)

end Aster71.Factors
end
end

/- AsterConjugatePoints71 -/
section
/-! All factors of a base prime contain every base-rational sample of the prime. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Factors
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical
local notation "Coord" => Fin 4

variable {E L : Type} [Field E] [Field L] [Algebra E L] [IsGalois E L]
  {H D : MvPolynomial Coord E}
  {F G P Q : MvPolynomial Coord L} {x : Coord → E}
  {a : Coord →₀ ℕ} {b u n m : ℕ}
local notation "ρ" => MvPolynomial.map (σ:=Coord) (algebraMap E L)
local notation "Aut" => L ≃ₐ[E] L

theorem prime_through {x : Coord → L} (h : F ≠ 0) (he : eval x F = 0) :
    ∃ Q : MvPolynomial Coord L,Prime Q ∧ Q ∣ F ∧ eval x Q = 0 := by
  induction F using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact False.elim (h rfl)
  | h₂ a ha => exact False.elim ((ha.map (eval x)).ne_zero he)
  | h₃ a p ha hp ih =>
    rw [map_mul] at he
    rcases mul_eq_zero.mp he with he|he
    · exact ⟨p,hp,dvd_mul_right ..,he⟩
    obtain ⟨Q,hQ,hd,hx⟩ := ih ha he
    exact ⟨Q,hQ,hd.trans (dvd_mul_left ..),hx⟩

def extPoint (L : Type) [Field L] [Algebra E L] (x : Coord → E) := algebraMap E L ∘ x

theorem eval_base (x : Coord → E) (H : MvPolynomial Coord E) :
    eval (extPoint L x) (ρ H) = algebraMap E L (eval x H) :=
  (map_eval _ _ _).symm

theorem eval_twist (g : Aut) (x : Coord → E) (P : MvPolynomial Coord L) :
    eval (extPoint L x) (twist g P) = g (eval (extPoint L x) P) := by
  have he : g.toRingEquiv.toRingHom ∘ extPoint L x = extPoint L x :=
    funext (fun i => g.commutes _)
  have h := map_eval g.toRingEquiv.toRingHom (extPoint L x) P
  rw [he] at h
  exact h.symm

theorem through (hH : Prime H) (hp : Prime P) (hd : P ∣ ρ H) (hx : eval x H = 0) :
    eval (extPoint L x) P = 0 := by
  have hn := (map_ne_zero_iff (ρ) (MvPolynomial.map_injective _ (algebraMap E L).injective)).mpr
    hH.ne_zero
  obtain ⟨Q,hQ,hq,hx'⟩ := prime_through hn (show eval (extPoint L x) (ρ H) = 0
    by rw [eval_base,hx,map_zero])
  obtain ⟨g,hg⟩ := transitive hH hp hd hQ hq
  have hz := map_dvd (eval (extPoint L x)) hg.dvd'
  rw [hx',zero_dvd_iff,eval_twist] at hz
  exact (map_eq_zero_iff g g.injective).mp hz

end Aster71.Factors
end
end

/- AsterBandRate71 -/
section
/-! The three scalar surface bounds with a common
scale. All are used with the same curve estimate. -/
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

namespace Band
variable (h : Band B₀ R b₀ u₀ s v₀ l)
include h

theorem solid (hr : r.Valid b.d)
    (hp : PhysicalBase k d ι n)
    (hj : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (hR : PolyBox k m R) (hm : m ≤ 1100000000)
    (haux : ∃ F, F ∉ Ideal.span {R} ∧ F.totalDegree ≤ 7652 ∧ ShortEq k F ∧
      ∀ z ∈ T, eval (j₀ z) F = 0) :
    RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _ => 1) 2 (7685000000/(l:ℚ)^2) := by
  obtain ⟨κ₀,hι⟩ := hp.inclusion
  have hn := hp.length
  have hx := hr.bounds.2.2.1
  exact hj.solid h.speed hι hp.deriv hp.char hr
    (by omega) hp.upper h.scale h.multiple (h.speed.vertical.trans h.room.flat.le)
    h.law h.deg h.indexSpeed h.active h.small h.prime hR hm haux

theorem pole (hr : r.Valid b.d)
    (hp : PhysicalBase k d ι n)
    (hj : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (ht : 100000000000000000 ≤ T.card) (hR : ShortEq k R)
    (hv : ∀ z ∈ T,eval (j₀ z) R = 0)
    (ha : ∀ z ∈ T,eval (j₀ z) (pderiv 3 R) ≠ 0)
    (hb : b₀ ≤ 20) (hv₀ : 7 ≤ v₀) (hv' : v₀ ≤ 11) (hs : v₀ ≤ s) (hs' : s ≤ 38) :
    RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _ => 1) 2 (89000^2/(l:ℚ)^2) := by
  exact hj.pole_surface hp hr ht h.prime hR hv ha h.speed
    h.scale h.multiple h.law h.active hb h.deg h.indexSpeed hv₀ hv' hs hs'

theorem unit (hr : r.Valid b.d) (hn : 1074472 ≤ n)
    (hj : JetData f ι u d j₀ T 3 n)
    (hv : ∀ z ∈ T,eval (j₀ z) R = 0) (ht : T.Nonempty) :
    B₀.Scene R T j₀ (fun _ => 1) (117445^2/(l:ℚ)^2) (117445/(l:ℚ)) := by
  apply h.scene hr hn hj _ _ (by norm_num) (h.ordinary hr hn hj)
  · intro z hz
    rw [thick_one,aeval_eq_eval]
    exact hv z hz
  simpa using card_pos.mpr ht

end Band
end Census
end Aster71
end
end

/- AsterLayerExact71 -/
section
/-! Exact ambient multiplicities and the effect of division
on the order of a section at each sample. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

def Exact (x : Coord → E) (F : MvPolynomial Coord E) (n : ℕ) :=
  ∃ a, Stem (around x F) a ∧ a.degree = n

namespace Exact

theorem of_ne (x : Coord → E) (hf : F ≠ 0) : ∃ n, Exact x F n := by
  obtain ⟨a,ha⟩ := Stem.of_ne (around_ne x hf)
  exact ⟨_,a,ha,rfl⟩

theorem contact (h : Exact x F n) : F ∈ thick x n := by
  obtain ⟨a,ha,rfl⟩ := h
  exact ha.thick

theorem upper (h : Exact x F n) : n ≤ F.totalDegree := by
  obtain ⟨a,ha,rfl⟩ := h
  exact (le_totalDegree (mem_support_iff.mpr ha.nonzero)).trans (around_degree ..)

theorem order (h : Exact x F n) : F ∈ thick x m ↔ m ≤ n := by
  constructor
  · obtain ⟨a,ha,rfl⟩ := h
    exact fun hh => le_of_not_gt (fun he => ha.nonzero (in_thick.mp hh _ he))
  exact fun he => thick_anti x he h.contact

theorem vanishes (h : Exact x F n) : eval x F = 0 ↔ 0 < n := by
  rw [←aeval_eq_eval,←thick_one,h.order]
  rfl

theorem absent (hx : eval x F ≠ 0) : Exact x F 0 := by
  obtain ⟨n,hn⟩ := of_ne x (show F ≠ 0 by rintro rfl;exact hx (map_zero _))
  exact Nat.eq_zero_of_not_pos (mt hn.vanishes.mpr hx) ▸ hn

theorem regular (hf : eval x F = 0) (hd : eval x (pderiv 3 F) ≠ 0) : Exact x F 1 := by
  obtain ⟨n,hn⟩ := of_ne x (show F ≠ 0 by rintro rfl;exact hd (by rw [map_zero,map_zero]))
  have hpos := hn.vanishes.mp hf
  have hlt : ¬2 ≤ n := by
    intro he
    apply hd
    rw [←aeval_eq_eval,←thick_one]
    exact partial_thick 3 (hn.order.mpr he)
  rwa [show 1=n by omega]

theorem mul (hf : Exact x F m) (hg : Exact x G n) : Exact x (F*G) (m+n) := by
  obtain ⟨a,ha,rfl⟩ := hf
  obtain ⟨b,hb,rfl⟩ := hg
  exact ⟨_,by rw [map_mul];exact ha.mul hb,map_add Finsupp.degree a b⟩

theorem pow (h : Exact x F m) (i : ℕ) : Exact x (F^i) (i*m) := by
  induction i with
  | zero =>
    rw [pow_zero,zero_mul]
    exact absent (by rw [map_one];exact one_ne_zero)
  | succ i ih =>
    rw [pow_succ,Nat.succ_mul]
    exact ih.mul h

theorem divide (h : Exact x F m) (hG : F*G ∈ thick x n) : G ∈ thick x (n-m) := by
  by_cases hg : G=0
  · rw [hg];exact Ideal.zero_mem _
  obtain ⟨a,ha⟩ := of_ne x hg
  have he := (h.mul ha).order.mp hG
  exact ha.order.mpr (by omega)

end Exact
end Aster71.Layers
end
end

/- AsterMandatory71 -/
section
/-! Excess incidence on a selected factor forces a prescribed
power in every layer. This step only uses the ordinary surface bound. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

theorem frame_factor (hf : F*G ∈ B.frame E a w) (hn : F ≠ 0) (hn' : G ≠ 0) :
    weightedTotalDegree B.S F ≤ a ∧ weightedTotalDegree B.T F ≤ w ∧
    G ∈ B.frame E (a-weightedTotalDegree B.S F) (w-weightedTotalDegree B.T F) := by
  obtain ⟨h₁,h₂⟩ := B.mem_frame.mp hf
  rw [←cap_equiv,weight_mul _ hn hn'] at h₁ h₂
  exact ⟨by omega,by omega,B.mem_frame.mpr ⟨cap_equiv.mp (by omega),cap_equiv.mp (by omega)⟩⟩

theorem factor_small (hf : F*G ∈ B.frame E a w) (hn : F ≠ 0) :
    G ∈ B.frame E a w := by
  by_cases he : G = 0
  · rw [he];exact Submodule.zero_mem _
  exact B.frame_mono (Nat.sub_le _ _) (Nat.sub_le _ _) (frame_factor hf hn he).2.2

def regular (H : MvPolynomial Coord E) (T : Finset J) (y : J → Coord → E) :=
  T.filter fun z => eval (y z) (pderiv 3 H) ≠ 0

theorem regular_mass (hm : Model B H b u) (hh : B.Scene H T y (fun _ => 1) A C)
    (hd : pderiv 3 H ≠ 0) :
    (T.card:ℚ)-A*mixed B.a B.b b u b u ≤ (regular H T y).card := by
  have h₀ := hm.derivative_bound hh hd
  have hx := card_filter_add_card_filter_not (s:=T) (fun z => eval (y z) (pderiv 3 H) = 0)
  change _ + (regular H T y).card = _ at hx
  rw [←hx,Nat.cast_add]
  linarith only [h₀]

theorem regular_force (hm : Model B H b u) (hh : B.Scene H T y (fun _ => 1) A C)
    (hl : A*mixed B.a B.b b u a w < ((z:ℚ)+1)*(regular H T y).card)
    (hf : F ∈ B.frame E a w)
    (ho : ∀ x ∈ regular H T y,F ∈ thick (y x) j) (hz : z < j) :
    H ∣ F := by
  by_contra hn
  let v := fun x => if eval (y x) (pderiv 3 H) ≠ 0 then j else 0
  have hc (x) (hx : x ∈ T) : F ∈ Ideal.span {H} ⊔ thick (y x) (v x) := by
    apply Ideal.mem_sup_right
    unfold v
    split
    · rename_i he
      exact ho _ (mem_filter.mpr ⟨hx,he⟩)
    exact in_thick.mpr (fun _ h => by omega)
  have h₀ := hh.proper (fun h => hn (Ideal.mem_span_singleton.mp h)) hf (hm.cost a w) hc
  have he : (∑ x ∈ T,v x*1:ℕ) = j*(regular H T y).card := by
    simp only [v,mul_one,←sum_filter,sum_const,smul_eq_mul]
    exact mul_comm _ _
  rw [he,Nat.cast_mul] at h₀
  have hi : ((z:ℚ)+1)*(regular H T y).card ≤ j*(regular H T y).card := by
    exact_mod_cast Nat.mul_le_mul_right _ hz
  linarith only [hl,h₀,hi]

theorem mandatory (hm : Model B H b u) (hh : B.Scene H T y (fun _ => 1) A C)
    (hl : A*mixed B.a B.b b u a w < ((z:ℚ)+1)*(regular H T y).card)
    (hf : F ∈ B.frame E a w)
    (ho : ∀ x ∈ regular H T y,F ∈ thick (y x) j) :
    H^(j-z) ∣ F := by
  induction j generalizing F with
  | zero => simp
  | succ j ih =>
    by_cases hz : z < j+1
    · obtain ⟨G,rfl⟩ := regular_force hm hh hl hf ho hz
      rw [show j+1-z=j-z+1 by omega,pow_succ']
      apply mul_dvd_mul_left
      apply ih (factor_small hf hm.prime.ne_zero)
      intro x hx
      obtain ⟨hx₀,hx₁⟩ := mem_filter.mp hx
      have he := hh.orders x hx₀
      rw [thick_one,aeval_eq_eval] at he
      exact (Exact.regular he hx₁).divide (ho x hx)
    rw [Nat.sub_eq_zero_of_le (by omega : j+1 ≤ z),pow_zero]
    exact one_dvd _

end Aster71.Layers
end
end

/- AsterPrior71 -/
section
/-! Requirements on a product removed from every section.
Both the empty product and two prescribed primes are allowed. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

def flat := scalarBox 6 1 (by decide) (by decide)

theorem flat_standard : flat.Standard := standard _ _

theorem cap_eq (h : B.Standard) (a w : ℕ) : B.frame E a w = flat.frame E a w := by
  ext F
  rw [B.mem_frame,flat.mem_frame,h.first,h.second,flat_standard.first,flat_standard.second]

theorem flat_mem : F ∈ flat.frame E a w ↔ F.totalDegree ≤ a ∧ idx F ≤ w := by
  rw [flat.mem_frame,flat_standard.first,flat_standard.second,←cap_equiv,←cap_equiv,one_weight,idx]

structure Prior (D : MvPolynomial Coord E) (T : Finset J) (y : J → Coord → E)
    (a w r t z : ℕ) : Prop where
  ne : D ≠ 0
  degree : r ≤ D.totalDegree
  index : t ≤ idx D
  divides : ∀ {j F},F ∈ flat.frame E a w → (∀ x ∈ T,F ∈ thick (y x) j) → D^(j-z) ∣ F

namespace Prior

theorem none (T : Finset J) (y : J → Coord → E) (a w z : ℕ) :
    Prior 1 T y a w 0 0 z :=
  ⟨one_ne_zero,by omega,by omega,fun _ _ => by simp⟩

theorem narrow (h : Prior D T y a w r t z) {a' w' r' t' z' : ℕ}
    (ha : a' ≤ a) (hw : w' ≤ w) (hr : r' ≤ r) (ht : t' ≤ t) (hz : z ≤ z') :
    Prior D T y a' w' r' t' z' := by
  refine ⟨h.ne,hr.trans h.degree,ht.trans h.index,fun {j F} hF he => ?_⟩
  exact (pow_dvd_pow _ (Nat.sub_le_sub_left hz j)).trans
    (h.divides (flat.frame_mono ha hw hF) he)

theorem two (h : Prior D T y a w r t z) {r' t' : ℕ}
    (h' : Prior G T y a w r' t' z) (hc : IsRelPrime D G) :
    Prior (D*G) T y a w (r+r') (t+t') z := by
  refine ⟨mul_ne_zero h.ne h'.ne,?_,?_,?_⟩
  · rw [totalDegree_mul_of_isDomain h.ne h'.ne]
    exact Nat.add_le_add h.degree h'.degree
  · rw [idx,weight_mul _ h.ne h'.ne]
    exact Nat.add_le_add h.index h'.index
  intro j F hF he
  rw [mul_pow]
  exact hc.pow.mul_dvd (h.divides hF he) (h'.divides hF he)

theorem of_model (hm : Model B H b u) (hh : B.Scene H S y (fun _ => 1) A C)
    (hd : pderiv 3 H ≠ 0) (hs : S ⊆ T)
    (hl : A*mixed B.a B.b b u a w <
      ((z:ℚ)+1)*((S.card:ℚ)-A*mixed B.a B.b b u b u)) :
    Prior H T y a w b u z := by
  have hb := hm.degree
  have hu := hm.index
  rw [hm.room.first,one_weight] at hb
  rw [hm.room.second] at hu
  refine ⟨hm.prime.ne_zero,hb.ge,hu.ge,fun {j F} hF ho => ?_⟩
  rw [←cap_eq hm.room.toStandard] at hF
  exact mandatory hm hh (hl.trans_le (mul_le_mul_of_nonneg_left
    (regular_mass hm hh hd) (by positivity))) hF (fun x hx => ho x (hs (mem_filter.mp hx).1))

end Prior
end Aster71.Layers
end
end

end
end UnitArc018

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
    (hR : R ∈ G) (hpR : Prime R) (hdeg : R.totalDegree ≤ 247)
    (hRk : ShortEq k R) (hact : active R 2) (hneq : ∀ z ∈ T, eval (j₀ z) (pderiv 2 R) ≠ 0)
    (hcheck : (planeMotion d R).check d b ι (ν Polynomial.X) n r.x ∉ G) :
    RateCap (B₀.chart E) G T j₀ (fun _ => 1) 1 (79200/(l:ℚ)) := by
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
  have h : Trace B₀ D U₁ j₀ l s v₀ 79200 :=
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
  if 96 ≤ s ∧ 96 ≤ v ∧ s ≤ 438 then 5951400000 else 7685000000

theorem planeFee_pos (s v : ℕ) : 0 < planeFee s v := by
  unfold planeFee
  split <;> decide

theorem thin_surface (hm : Model B₀ R b₀ u₀)
    (hj : JetData f ι (ν Polynomial.X) d j₀ T i₀ n)
    (hr : r.Valid b.d) (hd : PhysicalBase k d ι n)
    (hvar : i₀ ∈ R.vars) (ha : active R i₀) (hi : i₀ < 3)
    (hz : ∀ z ∈ T, ∀ i : Coord, i₀ < i → j₀ z i = 0)
    (hs : Speeds B₀ 6 s v₀) (hb : 2*(b₀-1) ≤ s) (hw : 2*(u₀-i₀.val)+1 ≤ v₀)
    (hdeg : b₀ ≤ 247) (hR : ShortEq k R) :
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
  let A := if 96 ≤ s ∧ 96 ≤ v₀ ∧ s ≤ 438 then (5951250000:ℚ)/6^2 else C₀*((r.surface:ℚ)/6)
  have hc' : (r.c:ℚ)+1 ≤ 117445 := by exact_mod_cast (show r.c+1 ≤ 117445 by have := hr.tight;omega)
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
      have hm' : (79200/(6:ℚ))*(r.surface/6) ≤ A := by
        rw [show A = (5951250000:ℚ)/6^2 from if_pos hsp]
        linarith only [show (r.surface:ℚ) ≤ 75084 by exact_mod_cast hr.ceiling]
      have heavy : Heavy B₀ P S j₀ s v₀ 6 (79200/(6:ℚ)) r.surface :=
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
    (hdeg : b₀ ≤ 247) :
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

section UnitArc019
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterExtract71 -/
section
/-! An exact filtration by successive powers of one factor.
Multiplication identifies each kernel with the next residual space. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

def extract (F : MvPolynomial Coord E) (V : Submodule E (MvPolynomial Coord E)) :=
  V.comap (LinearMap.mul E _ F)

theorem mem_extract : G ∈ extract F V ↔ F*G ∈ V := Iff.rfl

theorem extract_mul (F G : MvPolynomial Coord E) (V : Submodule E (MvPolynomial Coord E)) :
    extract G (extract F V) = extract (F*G) V := by
  ext H
  rw [mem_extract,mem_extract,mem_extract,mul_assoc]

theorem extract_le (hF : F ≠ 0) (hV : V ≤ flat.frame E a w) :
    extract F V ≤ flat.frame E a w :=
  fun _ h => factor_small (hV (mem_extract.mp h)) hF

theorem extract_eq (hF : F ≠ 0) (hV : ∀ p ∈ V,F ∣ p) :
    finrank E (extract F V) = finrank E V := by
  have hh : (extract F V).map (LinearMap.mul E _ F) = V := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact hq
    intro hp
    obtain ⟨q,rfl⟩ := hV _ hp
    exact ⟨q,hp,rfl⟩
  have he := (Submodule.equivMapOfInjective (LinearMap.mul E _ F)
    (fun _ _ he => mul_left_cancel₀ hF he) (extract F V)).finrank_eq
  rwa [hh] at he

theorem extract_one (V : Submodule E (MvPolynomial Coord E)) : extract 1 V = V := by
  ext F
  rw [mem_extract,one_mul]

theorem extract_step [FiniteDimensional E V] (hH : H ≠ 0) :
    Box.imageDim (Ideal.span {H}) V + finrank E (extract H V) = finrank E V := by
  have hh : V ⊓ LinearMap.ker (Ideal.Quotient.mkₐ E (Ideal.span {H})).toLinearMap =
      (extract H V).map (LinearMap.mul E _ H) := by
    ext p
    rw [Submodule.mem_inf,LinearMap.mem_ker]
    change p ∈ V ∧ Ideal.Quotient.mk _ p = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
    constructor
    · rintro ⟨hp,q,rfl⟩
      exact ⟨q,hp,rfl⟩
    rintro ⟨q,hq,rfl⟩
    exact ⟨hq,q,rfl⟩
  have hs := filtered_rank (Ideal.Quotient.mkₐ E (Ideal.span {H})).toLinearMap V
  rw [hh,(Submodule.equivMapOfInjective (LinearMap.mul E _ H)
    (fun _ _ he => mul_left_cancel₀ hH he) _).finrank_eq.symm] at hs
  exact hs

theorem extract_sum (hV : V ≤ flat.frame E a w) (hH : H ≠ 0) (hF : F ≠ 0)
    (hdiv : ∀ p ∈ V,F ∣ p) (j : ℕ) :
    (∑ i ∈ range j,Box.imageDim (Ideal.span {H}) (extract (F*H^i) V)) +
      finrank E (extract (F*H^j) V) = finrank E V := by
  induction j with
  | zero => rw [range_zero,sum_empty,zero_add,pow_zero,mul_one,extract_eq hF hdiv]
  | succ j ih =>
    have _ := Submodule.finiteDimensional_of_le
      (extract_le (mul_ne_zero hF (pow_ne_zero j hH)) hV)
    rw [sum_range_succ,add_assoc,pow_succ,←mul_assoc,←extract_mul (F*H^j) H,extract_step hH]
    exact ih

end Aster71.Layers
end
end

/- AsterEnvelope71 -/
section
/-! The residual box after removing the prescribed powers
and the tested factor. Empty boxes have zero rank. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

def debit (a w c d : ℕ) :=
  if c ≤ a ∧ d ≤ w then flat.count (a-c) (w-d) else 0

theorem idx_pow (h : F ≠ 0) (n : ℕ) : idx (F^n) = n*idx F := by
  induction n with
  | zero =>
    rw [pow_zero,zero_mul]
    exact Nat.eq_zero_of_le_zero (cap_equiv.mpr WeightCap.one)
  | succ n ih =>
    rw [pow_succ,Nat.succ_mul,idx,weight_mul _ (pow_ne_zero _ h) h]
    exact congrArg (· + idx F) ih

structure Envelope (V : Submodule E (MvPolynomial Coord E))
    (a w c d : ℕ) : Prop where
  frame : V ≤ flat.frame E (a-c) (w-d)
  fit : V ≠ ⊥ → c ≤ a ∧ d ≤ w

namespace Envelope

theorem rank (h : Envelope V a w r t) : finrank E V ≤ debit a w r t := by
  unfold debit
  split
  · exact (Submodule.finrank_mono h.frame).trans_eq (flat.frame_rank _ _ _)
  rename_i he
  have hh : V = ⊥ := Classical.byContradiction (fun hn => he (h.fit hn))
  rw [hh,finrank_bot]

theorem of_extraction (hV : V ≤ flat.frame E a w) (hF : F ≠ 0)
    (hr : r ≤ F.totalDegree) (ht : t ≤ idx F) :
    Envelope (extract F V) a w r t := by
  have h₀ {G : MvPolynomial Coord E} (hg : G ∈ extract F V) (hG : G ≠ 0) :
      r ≤ a ∧ t ≤ w ∧ G ∈ flat.frame E (a-r) (w-t) := by
    have hh := flat_mem.mp (hV (mem_extract.mp hg))
    rw [totalDegree_mul_of_isDomain hF hG,idx,weight_mul _ hF hG] at hh
    rw [flat_mem]
    unfold idx at *
    omega
  refine ⟨fun G hg => ?_,fun hn => ?_⟩
  · by_cases hG : G = 0
    · rw [hG];exact Submodule.zero_mem _
    exact (h₀ hg hG).2.2
  by_contra h
  apply hn
  apply eq_bot_iff.mpr
  intro G hg
  apply (Submodule.mem_bot _).mpr
  by_contra hG
  exact h ⟨(h₀ hg hG).1,(h₀ hg hG).2.1⟩

end Envelope

def residual (D H : MvPolynomial Coord E) (V : Submodule E (MvPolynomial Coord E))
    (j z i : ℕ) := extract (D^(j-z)*H^i) V

theorem envelope (hV : V ≤ flat.frame E a w)
    (hp : Prior D T y a w r t z) (h : TypeCap H b u) (j i : ℕ) :
    Envelope (residual D H V j z i) a w ((j-z)*r+i*b) ((j-z)*t+i*u) := by
  have hd := pow_ne_zero (j-z) hp.ne
  have hh := pow_ne_zero i h.prime.ne_zero
  refine Envelope.of_extraction hV (mul_ne_zero hd hh) ?_ ?_
  · rw [totalDegree_mul_of_isDomain hd hh,pow_degree hp.ne,pow_degree h.prime.ne_zero,h.degree]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hp.degree) _
  change _ ≤ weightedTotalDegree Fin.val (D^(j-z)*H^i)
  rw [weight_mul _ hd hh,←idx,←idx,idx_pow hp.ne,idx_pow h.prime.ne_zero,h.index]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hp.index) _

end Aster71.Layers
end
end

/- AsterLayerStage71 -/
section
/-! A physical layer has high ambient contact at the initial
points. Passing to a complementary factor preserves this contact before
we remove its own powers. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

structure Stage (T : Finset J) (y : J → Coord → E) (a w j : ℕ)
    (V : Submodule E (MvPolynomial Coord E)) : Prop where
  cap : V ≤ flat.frame E a w
  contact : ∀ F ∈ V,∀ x ∈ T,F ∈ thick (y x) j

def roomAt (a w b u r t z j : ℕ) := debit a w ((j-z)*r+j*b) ((j-z)*t+j*u)

def partAt (H D : MvPolynomial Coord E) (V : Submodule E (MvPolynomial Coord E))
    (j z i : ℕ) := Box.imageDim (Ideal.span {H}) (residual D H V j z i)

/-- The smallest degree in a window controls the number of factors
    that can be removed, including the prior powers already extracted. -/
def depthBound (a r z L : ℕ) := (a + z*r)/(L+r) + 1

namespace Stage
variable (h : Stage T y a w j V) (hp : Prior D T y a w r t z)
  (hH : TypeCap H b u)
include h

theorem small (h₀ : j > a) (ht : T.Nonempty) : V = ⊥ := by
  apply eq_bot_iff.mpr
  intro F hF
  apply (Submodule.mem_bot _).mpr
  by_contra hn
  obtain ⟨x,hx⟩ := ht
  obtain ⟨n,he⟩ := Exact.of_ne (y x) hn
  exact h₀.not_ge (((he.order.mp (h.contact _ hF _ hx)).trans he.upper).trans
    (flat_mem.mp (h.cap hF)).1)

include hp hH

theorem rank :
    finrank E V ≤ roomAt a w b u r t z j + ∑ i ∈ range j,partAt H D V j z i := by
  have he := extract_sum h.cap hH.prime.ne_zero (pow_ne_zero (j-z) hp.ne)
    (fun F hF => hp.divides (h.cap hF) (h.contact F hF)) j
  rw [←he,add_comm]
  exact Nat.add_le_add_right (envelope h.cap hp hH j j).rank _

theorem rank_trim {L : ℕ} (hl : 0 < L) (hb : L ≤ b) :
    finrank E V ≤ roomAt a w b u r t z j +
      ∑ i ∈ range (min j (depthBound a r z L)),partAt H D V j z i := by
  let R := depthBound a r z L
  by_cases hj : j ≤ R
  · rw [min_eq_left hj]
    exact h.rank hp hH
  have hs : a+z*r < R*(L+r) := by
    rw [show R = (a+z*r)/(L+r)+1 from rfl]
    exact (Nat.div_lt_iff_lt_mul (show 0 < L+r by omega)).mp (by omega)
  have hj' : R ≤ j := by omega
  have h₁ := Nat.mul_le_mul_right r (show R ≤ j-z+z by omega)
  rw [Nat.add_mul] at h₁
  rw [Nat.mul_add] at hs
  have h₂ := Nat.mul_le_mul_left R hb
  have hbad : ¬ ((j-z)*r+R*b ≤ a ∧ (j-z)*t+R*u ≤ w) := by omega
  have hzero := (envelope h.cap hp hH j R).rank
  rw [debit, if_neg hbad] at hzero
  have he := extract_sum h.cap hH.prime.ne_zero (pow_ne_zero (j-z) hp.ne)
    (fun F hF => hp.divides (h.cap hF) (h.contact F hF)) R
  rw [min_eq_right hj',←he,add_comm]
  exact Nat.add_le_add_right (hzero.trans (Nat.zero_le _)) _

theorem forced (hc : IsRelPrime D H) (hf : ∀ p ∈ V,H^j ∣ p) :
    finrank E V ≤ roomAt a w b u r t z j := by
  have he : ∀ p ∈ V,D^(j-z)*H^j ∣ p :=
    fun p hp' => hc.pow.mul_dvd (hp.divides (h.cap hp') (h.contact p hp')) (hf p hp')
  rw [←extract_eq (mul_ne_zero (pow_ne_zero (j-z) hp.ne)
    (pow_ne_zero j hH.prime.ne_zero)) he]
  exact (envelope h.cap hp hH j j).rank

omit hH hp in
theorem residual_contact (hS : S ⊆ T)
    (hd : ∀ x ∈ S,eval (y x) D ≠ 0)
    (he : ∀ x ∈ S,Exact (y x) H (e x))
    (hF : F ∈ residual D H V j z i) (x) (hx : x ∈ S) :
    F ∈ thick (y x) (j-i*e x) := by
  have hr := ((Exact.absent (hd x hx)).pow (j-z)).mul ((he _ hx).pow i)
  rw [mul_zero,zero_add] at hr
  exact hr.divide (h.contact _ (mem_extract.mp hF) _ (hS hx))

end Stage
end Aster71.Layers
end
end

/- AsterLayerCost71 -/
section
/-! Normalize the leading and mixed coefficients by the tile
scale. A factor of 720 clears the numerical denominators. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {l : ℕ}

def strength (B : Box Coord) (l b u : ℕ) : ℚ :=
  720 * volume B.a B.b b u / (l:ℚ)^3

def charge (B : Box Coord) (l b u a w : ℕ) : ℚ :=
  720 * mixed B.a B.b b u a w / (l:ℚ)^2

theorem charge_add (B : Box Coord) (l b u a w r t : ℕ) :
    charge B l b u (a+r) (w+t) = charge B l b u a w + charge B l b u r t := by
  unfold charge mixed
  push_cast
  ring

theorem charge_mul (B : Box Coord) (l b u i a w : ℕ) :
    charge B l b u (i*a) (i*w) = i * charge B l b u a w := by
  unfold charge mixed
  push_cast
  ring

theorem charge_nonneg (hB : Room B) (l b u a w : ℕ) : 0 ≤ charge B l b u a w := by
  have hh : (B.b:ℚ) ≤ B.a := by exact_mod_cast hB.flat.le
  unfold charge mixed
  apply div_nonneg _ (sq_nonneg _)
  apply mul_nonneg (by norm_num)
  apply div_nonneg _ (by norm_num)
  apply mul_nonneg _ (by positivity)
  have h₁ := mul_le_mul_of_nonneg_left hh (show 0 ≤ (u:ℚ)*w by positivity)
  linarith only [h₁,(show 0 ≤ (u:ℚ)*w*B.b by positivity),
    (show 0 ≤ (u:ℚ)*a*B.b by positivity),(show 0 ≤ (w:ℚ)*b*B.b by positivity)]

theorem charge_mono (hB : Room B) (l b u : ℕ) (ha : a ≤ r) (hw : w ≤ t) :
    charge B l b u a w ≤ charge B l b u r t := by
  have he := charge_add B l b u a w (r-a) (t-w)
  rw [Nat.add_sub_of_le ha,Nat.add_sub_of_le hw] at he
  exact (le_add_of_nonneg_right (charge_nonneg hB _ _ _ _ _)).trans_eq he.symm

theorem charge_balance (hB : Room B) (l : ℕ)
    (ha : (j-z)*r+i*b ≤ a) (hw : (j-z)*t+i*u ≤ w) :
    charge B l b u (a-((j-z)*r+i*b)+3) (w-((j-z)*t+i*u)+3) ≤
      charge B l b u (a+3) (w+3) + z*charge B l b u r t -
      i*charge B l b u b u - j*charge B l b u r t := by
  have hh := charge_add B l b u ((j-z)*r+i*b) ((j-z)*t+i*u)
    (a-((j-z)*r+i*b)+3) (w-((j-z)*t+i*u)+3)
  rw [←add_assoc,←add_assoc,Nat.add_sub_of_le ha,Nat.add_sub_of_le hw,
    charge_add B l b u ((j-z)*r),charge_mul,charge_mul] at hh
  have hz : (j:ℚ) ≤ ((j-z:ℕ):ℚ)+z := by exact_mod_cast (show j ≤ j-z+z by omega)
  linarith only [hh,mul_le_mul_of_nonneg_right hz (charge_nonneg hB l b u r t)]

theorem renormalize (hl : 0 < l) (B : Box Coord) (b u a w : ℕ) (f : ℚ) :
    2*(f/(l:ℚ)^2)*(mixed B.a B.b b u a w/2) = (f/720)*charge B l b u a w := by
  unfold charge
  ring

end Aster71.Layers
end
end

/- AsterGauge71 -/
section
/-! A scalar chart with rational slope s/20. Only the tile scale depends on the denominator. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {s : ℚ} {l : ℕ}

def vRate (u : ℕ) := 2*u-5
def sRate (b u : ℕ) := max (33*vRate u/20) (2*(b-1))
def originRate (b u : ℕ) := max (33*vRate u) (40*(b-1))

def costH (b u : ℕ) (s : ℚ) : ℚ :=
  let v : ℚ := vRate u
  ((6*b-11*u)*20*v+18*u*s)*v^2

def costM (b u : ℕ) (s : ℚ) (a w : ℕ) : ℚ :=
  let v : ℚ := vRate u
  v*(20*v*(6*u*a+6*w*b-11*u*w)+12*u*w*s)

structure Gauge (B : Box Coord) (b u l : ℕ) (s : ℚ) : Prop extends Room B where
  speed : Speeds B l (sRate b u) (vRate u)
  scale : l ≤ 49584
  multiple : 3 ∣ l
  hor : (B.a:ℚ)*20 = l*s
  vert : B.b = l*vRate u
  low : 3 ≤ u
  high : b ≤ 247

namespace Gauge
variable (h : Gauge B b u l s)
include h

theorem band (hH : TypeCap H b u) (hi : 3 ∈ H.vars) :
    Band B H b u (sRate b u) (vRate u) l :=
  ⟨hH.model h.toRoom,hi,h.high,h.speed,h.scale,h.multiple,le_max_right ..,
    by have := h.low;unfold vRate;omega⟩

theorem volume_eq : strength B l b u = costH b u s := by
  have hl : 0 < (l:ℚ) := Nat.cast_pos.mpr h.speed.pos
  have he : (B.a:ℚ) = l*s/20 := by linarith only [h.hor]
  unfold strength Census.volume costH
  rw [he,h.vert,Nat.cast_mul]
  field_simp
  ring

theorem mixed_eq (a w : ℕ) : charge B l b u a w = costM b u s a w := by
  have hl : 0 < (l:ℚ) := Nat.cast_pos.mpr h.speed.pos
  have he : (B.a:ℚ) = l*s/20 := by linarith only [h.hor]
  unfold charge mixed costM
  rw [he,h.vert,Nat.cast_mul]
  field_simp
  ring

end Gauge

theorem gauge {j : ℕ} (hu : 3 ≤ u) (hb : b ≤ 247)
    (hv : 33*(vRate u:ℚ) ≤ s) (hs : 40*((b-1:ℕ):ℚ) ≤ s)
    (hl : 1 ≤ l) (hl' : l ≤ 247) (he : l*s = j) :
    ∃ B : Box Coord,∃ l, Gauge B b u l s := by
  have h₁ : 33*(l*vRate u) ≤ j := by
    have hh := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg l)
    exact_mod_cast (show 33*((l:ℚ)*vRate u) ≤ (j:ℚ) by linarith only [hh,he])
  have h₂ : 40*(l*(b-1)) ≤ j := by
    have hh := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg l)
    exact_mod_cast (show 40*((l:ℚ)*((b-1:ℕ):ℚ)) ≤ (j:ℚ) by linarith only [hh,he])
  have hv' : 0 < vRate u := by unfold vRate;omega
  have hp : 0 < l*vRate u := by positivity
  have hm : 120*l*vRate u < 6*j := by rw [mul_assoc];omega
  have hn : 6*(20*l*vRate u) = 120*l*vRate u := by ring
  have hd : 6*(20*l*vRate u) ≤ 6*j := hn.le.trans hm.le
  have hq : 120*l*sRate b u ≤ 6*j := by
    unfold sRate
    rw [mul_max_of_nonneg _ _ (show 0 ≤ 120*l by omega)]
    refine max_le ?_ ?_
    · have h₃ : 20*(33*vRate u/20) ≤ 33*vRate u := by omega
      have h₄ := Nat.mul_le_mul_left l h₃
      rw [show 120*l*(33*vRate u/20) = 6*(l*(20*(33*vRate u/20))) by ring]
      rw [show l*(33*vRate u) = 33*(l*vRate u) by ring] at h₄
      omega
    rw [show 120*l*(2*(b-1))=240*(l*(b-1)) by ring]
    omega
  have h₀ := standard (show 0 < 20*l*vRate u by positivity) hd
  refine ⟨scalarBox _ _ (by positivity) hd,120*l,
    ⟨h₀,hn.trans_lt hm,dvd_mul_right ..⟩,
    ⟨h₀.first,h₀.second,by positivity,by unfold sRate;omega,hv',hq,hn.ge⟩,
    by omega,by omega,?_,hn,hu,hb⟩
  change ((6*j:ℕ):ℚ)*20 = ((120*l:ℕ):ℚ)*s
  push_cast
  linarith only [he]

end Aster71.Layers
end
end

/- AsterLayerScale71 -/
section
/-! Rescaling the moving-part inequality and the error estimate.
No rounding is needed in the algebraic part of the proof. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {f h M g l τ X₀ S₀ Y₀ ε κ : ℚ}

def cube (x : ℚ) := (max 0 x)^3

theorem cube_pos (x : ℚ) : 0 ≤ cube x := pow_nonneg (le_max_left ..) _

theorem cube_mono {x y : ℚ} (h : x ≤ y) : cube x ≤ cube y :=
  pow_le_pow_left₀ (le_max_left ..) (max_le_max le_rfl h) _

theorem cube_smul (hc : 0 ≤ C) (x : ℚ) : cube (C*x) = C^3*cube x := by
  unfold cube
  rw [←mul_pow,mul_max_of_nonneg _ _ hc,mul_zero]

theorem cube_bound (hl : 0 < l) (hf : 0 < f)
    (hh : 27*(h/6)^2*g*(2*(f/l^2))^3 ≤ (max 0 ((f/720)*M+(f/720)*ε-S₀))^3) :
    6*720*(720*h/l^3)^2*g ≤ cube (M+ε-(720/f)*S₀) := by
  apply le_of_mul_le_mul_left _ (show 0 < (f/720)^3 by positivity)
  rw [←cube_smul (by positivity)]
  rw [show f/720*(M+ε-720/f*S₀)=f/720*M+f/720*ε-S₀ by field_simp <;> ring]
  apply le_trans _ hh
  exact le_of_eq (by field_simp <;> ring)

theorem cube_error (hl : 0 < l) (hf : 0 < f)
    (hτ : 0 ≤ τ) (hy : 0 ≤ Y₀)
    (hs : S₀ ≤ (f/720)*M)
    (hε : 117445*Y₀*τ*M ≤ ε^2*f) :
    2*(117445/l*(τ/l))*(Y₀*l^2/(2*720))*S₀ ≤ ((f/720)*ε)^2 := by
  calc
    _ ≤ 2*(117445/l*(τ/l))*(Y₀*l^2/(2*720))*((f/720)*M) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = f/720^2 * (117445*Y₀*τ*M) := by field_simp <;> ring
    _ ≤ f/720^2 * (ε^2*f) := mul_le_mul_of_nonneg_left hε (by positivity)
    _ = _ := by ring

theorem charge_le {l : ℕ} (hl : 0 < l)
    (hy : charge B l b u a w ≤ Y₀) :
    mixed B.a B.b b u a w / 2 ≤ Y₀*(l:ℚ)^2/(2*720) := by
  unfold charge at hy
  have hh := (div_le_iff₀ (by positivity : 0 < (l:ℚ)^2)).mp hy
  linarith only [hh]

end Aster71.Layers
end
end

/- AsterLayerBudget71 -/
section
/-! The multiplicity budget and the maximum error allowed for
the moving part, uniform over all residual layers. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {l : ℕ} {f τ Y₀ ε κ : ℚ}

structure Tested (B : Box Coord) (H : MvPolynomial Coord E) (b u l : ℕ)
    (T : Finset J) (y : J → Coord → E) (e : J → ℕ) (f κ : ℚ) : Prop where
  model : Model B H b u
  chart : Accessible (Ideal.span {H})
  sep : pderiv 3 H ≠ 0
  scale : 0 < l
  price : 0 < f
  scene : B.Scene H T y e (f/(l:ℚ)^2) (117445/(l:ℚ))
  orders : ∀ x ∈ T,Exact (y x) H (e x)
  positive : ∀ x ∈ T,0 < e x
  top : charge B l b u b u ≤ κ

structure Margin (B : Box Coord) (b u l a w : ℕ) (N : ℕ) (f κ ε : ℚ) : Prop where
  pos : 0 < ε
  window : ∃ τ : ℚ,0 ≤ τ ∧ ((a+3:ℕ):ℚ) ≤ (τ/l)*B.a ∧ ((w+3:ℕ):ℚ) ≤ (τ/l)*B.b ∧
    117445*charge B l b u (a+3) (w+3)*τ*min ((720/f)*N+κ/2) (2*((720/f)*N)+κ/6) ≤ ε^2*f

namespace Tested
variable (h : Tested B H b u l T y e f κ)
include h

theorem singular : ((∑ x ∈ T,(e x-1)*e x:ℕ):ℚ) ≤ (f/720)*κ := by
  have hf := B.mem_frame.mp h.model.frame
  have hf' : pderiv 3 H ∈ B.frame E b u := B.mem_frame.mpr
    ⟨(hf.1.pd 3).mono (Nat.sub_le ..),(hf.2.pd 3).mono (Nat.sub_le ..)⟩
  have hh := h.scene.proper (v:=fun x => e x-1) (partial_out h.sep) hf' (h.model.cost b u)
    (fun x hx => Ideal.mem_sup_right (Box.diff_thick 3 (h.scene.orders x hx)))
  rw [renormalize h.scale] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left h.top (div_nonneg h.price.le (by norm_num)))

theorem total : ((∑ x ∈ T,e x:ℕ):ℚ) ≤ T.card+(f/720)*κ/2 := by
  linarith only [Box.sum_extra e T,h.singular]

theorem total_min : ((∑ x ∈ T,e x:ℕ):ℚ) ≤ (f/720) *
    min ((720/f)*T.card+κ/2) (2*((720/f)*T.card)+κ/6) := by
  have hf := h.price
  have one : f/720*(720/f) = 1 := by field_simp
  have hi (n : ℕ) : 6*n ≤ (n-1)*n + 12 := by
    by_cases he : n ≤ 3
    · interval_cases n <;> decide
    have hn : (n-1)*n+n = n*n := by
      rw [← Nat.succ_mul,show Nat.succ (n-1) = n by omega]
    nlinarith
  have hn := Finset.sum_le_sum (s:=T) (fun x _ => hi (e x))
  rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul] at hn
  have hr : 6*((∑ x ∈ T,e x:ℕ):ℚ) ≤
      ((∑ x ∈ T,(e x-1)*e x:ℕ):ℚ)+T.card*12 := by exact_mod_cast hn
  rw [mul_min_of_nonneg _ _ (show 0 ≤ f/720 by positivity)]
  refine le_min ?_ ?_
  · rw [mul_add,←mul_assoc,one,one_mul]
    linarith only [h.total]
  rw [mul_add,mul_left_comm (f/720) 2,←mul_assoc (f/720) (720/f),one,one_mul]
  linarith only [hr,h.singular]

theorem error (hm : Margin B b u l a w T.card f κ ε) :
    ∃ L : ℚ, 0 ≤ L ∧ ((a+3:ℕ):ℚ) ≤ L*B.a ∧ ((w+3:ℕ):ℚ) ≤ L*B.b ∧
      2*(117445/l*L)*(charge B l b u (a+3) (w+3)*(l:ℚ)^2/(2*720))*((∑ x ∈ T,e x:ℕ):ℚ) ≤
      ((f/720)*ε)^2 := by
  obtain ⟨τ,hτ,h₁,h₂,hε⟩ := hm.window
  exact ⟨τ/l,div_nonneg hτ (Nat.cast_nonneg _),h₁,h₂,
    cube_error (Nat.cast_pos.mpr h.scale) h.price hτ
      (charge_nonneg h.model.room _ _ _ _ _) h.total_min hε⟩

end Tested
end Aster71.Layers
end
end

/- AsterLayerBound71 -/
section
/-! The normalized positive-part cube bounds the rank surviving
each power of the tested factor. A missing box contributes zero. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {l a₀ w₀ : ℕ} {f τ Y₀ ε κ : ℚ} {v : J → ℕ}

namespace Tested
variable (h : Tested B H b u l S y e f κ)
include h

theorem bound [Infinite E] (hm : Margin B b u l a w S.card f κ ε)
    (ha : a₀ ≤ a) (hw : w₀ ≤ w) (hV : V ≤ flat.frame E a₀ w₀)
    (hv : ∀ F ∈ V,∀ x ∈ S,F ∈ thick (y x) (v x)) :
    6*720*(strength B l b u)^2*Box.imageDim (Ideal.span {H}) V ≤
      cube (charge B l b u (a₀+3) (w₀+3)+ε -
        (720/f)*((∑ x ∈ S,v x*e x:ℕ):ℚ)) := by
  obtain ⟨L,hL,h₁,h₂,h₃⟩ := h.error hm
  have ha' := Nat.add_le_add_right ha 3
  have hw' := Nat.add_le_add_right hw 3
  rw [←cap_eq h.model.room.toStandard] at hV
  have he := h.scene.bound h.chart hV (h.model.cost _ _) (h.model.cost _ _)
    (charge_le h.scale (charge_mono h.model.room _ _ _ ha' hw'))
    hL ((Nat.cast_le.mpr ha').trans h₁) ((Nat.cast_le.mpr hw').trans h₂)
    (mul_pos (div_pos h.price (by norm_num)) hm.pos) h₃
    (v:=v) (fun F hF x hx => Ideal.mem_sup_right (hv F hF x hx))
  rw [h.model.leading,renormalize h.scale] at he
  exact cube_bound (Nat.cast_pos.mpr h.scale) h.price he

theorem residual_bound [Infinite E] (hm : Margin B b u l a w S.card f κ ε)
    (hp : Prior D T y a w r t z) (hV : Stage T y a w j V)
    (hS : S ⊆ T) (hd : ∀ x ∈ S,eval (y x) D ≠ 0) (i : ℕ) :
    6*720*(strength B l b u)^2*partAt H D V j z i ≤
      cube (charge B l b u (a+3) (w+3)+ε + z*charge B l b u r t -
        i*charge B l b u b u - j*charge B l b u r t -
        (720/f)*((∑ x ∈ S,(j-i*e x)*e x:ℕ):ℚ)) := by
  have hH : TypeCap H b u := by
    have h₁ := h.model.degree
    have h₂ := h.model.index
    rw [h.model.room.first,one_weight] at h₁
    rw [h.model.room.second] at h₂
    exact ⟨h.model.prime,h₁,h₂⟩
  have hh := envelope hV.cap hp hH j i
  by_cases h₀ : residual D H V j z i = ⊥
  · rw [partAt,h₀,Box.imageDim,Submodule.map_bot,finrank_bot,Nat.cast_zero,mul_zero]
    exact cube_pos _
  have h₁ := h.bound hm (Nat.sub_le ..) (Nat.sub_le ..) hh.frame
    (v:=fun x => j-i*e x) (fun F hF x hx => hV.residual_contact hS hd h.orders hF _ hx)
  refine h₁.trans (cube_mono (sub_le_sub ?_ le_rfl))
  obtain ⟨ha,hw⟩ := hh.fit h₀
  linarith only [charge_balance h.model.room l ha hw]

end Tested
end Aster71.Layers
end
end

/- AsterLayerConvex71 -/
section
/-! A supporting-plane proof of both convexity estimates.
The second permits the numerical checks on an interval to use only
its two endpoints. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {p x₀ x₁ x₂ c d g h s : ℚ}

theorem support_cube (hp : 0 ≤ p) (x : ℚ) :
    3*p^2*x - 2*p^3 ≤ cube x := by
  unfold cube
  rcases le_total x 0 with hx|hx
  · rw [max_eq_left hx,zero_pow (by decide : 3≠0)]
    exact sub_nonpos_of_le ((mul_nonpos_of_nonneg_of_nonpos (by positivity) hx).trans
      (by positivity))
  rw [max_eq_right hx]
  have hh : 0 ≤ (x-p)^2*(x+2*p) := by positivity
  linarith only [hh]

theorem contact_cube (x : ℚ) :
    3*(max 0 x)^2*x - 2*(max 0 x)^3 = cube x := by
  unfold cube
  rcases le_total x 0 with hx|hx
  · rw [max_eq_left hx];ring
  rw [max_eq_right hx];ring

theorem jensen (h : J → ℚ) (T : Finset J) (x : ℚ) (he : ∑ z ∈ T,h z = T.card*x) :
    T.card*cube x ≤ ∑ z ∈ T,cube (h z) := by
  have hh := sum_le_sum (s:=T) (fun z _ => support_cube (le_max_left 0 x) (h z))
  rw [sum_sub_distrib,←mul_sum,he,sum_const,nsmul_eq_mul] at hh
  rw [←contact_cube]
  exact (le_of_eq (by ring)).trans hh

def scaled (h x : ℚ) := cube x / (6*720*h^2)

theorem scaled_pos (h x : ℚ) : 0 ≤ scaled h x :=
  div_nonneg (cube_pos _) (by positivity)

theorem scaled_lower (hp : 0 ≤ p) (hh : 0 < h) (x : ℚ) :
    3*p^2*x - 2*p^3*h ≤ (6*720)*scaled h x := by
  have he := support_cube (mul_nonneg hp hh.le) x
  unfold scaled
  field_simp
  linarith only [he]

theorem scaled_exact (hh : 0 < h) (x : ℚ) :
    3*(max 0 x/h)^2*x - 2*(max 0 x/h)^3*h = (6*720)*scaled h x := by
  unfold scaled
  rw [←contact_cube]
  field_simp

theorem scaled_chord (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hh : 0 < h) (hg : 0 < g) (hs : 0 < s)
    (he : h = c*g+d*s) (hx : x₀ = c*x₁+d*x₂) :
    scaled h x₀ ≤ c*scaled g x₁ + d*scaled s x₂ := by
  let p := max 0 x₀ / h
  have hp : 0 ≤ p := div_nonneg (le_max_left ..) hh.le
  have h₁ := mul_le_mul_of_nonneg_left (scaled_lower hp hg x₁) hc
  have h₂ := mul_le_mul_of_nonneg_left (scaled_lower hp hs x₂) hd
  have h₀ : 3*p^2*x₀ - 2*p^3*h = 6*720*scaled h x₀ := scaled_exact hh x₀
  have ht : 3*p^2*x₀-2*p^3*h = 3*p^2*(c*x₁+d*x₂)-2*p^3*(c*g+d*s) := by
    rw [←he,←hx]
  linarith only [ht,h₀,h₁,h₂]

end Aster71.Layers
end
end

/- AsterLayerAverage71 -/
section
/-! Jensen's inequality over the sample multiplicities, before
summing over either of the layer indices. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise

local notation "Coord" => Fin 4
variable {E J : Type} [Field E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {V : Submodule E (MvPolynomial Coord E)}
  {b u i j m n a w q r t z : ℕ}
  {T S : Finset J} {y : J → Coord → E} {e : J → ℕ}
  {A C : ℚ}

variable {g h d k c p Z₀ : ℚ} {l : ℕ} {f κ ε : ℚ}

def debt (j i e : ℕ) : ℚ := (↑((j-i*e)*e:ℕ):ℚ)

def cell (h k c Z₀ d : ℚ) (e i j : ℕ) :=
  scaled h (Z₀-i*k-j*c-d*debt j i e)

theorem cell_pos (h k c Z₀ d : ℚ) (e i j : ℕ) : 0 ≤ cell h k c Z₀ d e i j :=
  scaled_pos _ _

theorem average (hh : 0 < h)
    (hg : 6*720*h^2*g ≤ cube (Z₀-i*k-j*c-p*((∑ x ∈ S,(j-i*e x)*e x:ℕ):ℚ))) :
    S.card*g ≤ ∑ x ∈ S,cell h k c Z₀ (p*S.card) (e x) i j := by
  have he : ∑ x ∈ S,(Z₀-i*k-j*c-(p*S.card)*debt j i (e x)) =
      S.card*(Z₀-i*k-j*c-p*((∑ x ∈ S,(j-i*e x)*e x:ℕ):ℚ)) := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,←mul_sum]
    simp only [debt,←Nat.cast_sum]
    ring
  have hj := jensen _ _ _ he
  have h₀ := mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg S.card)
  unfold cell scaled
  rw [←sum_div,le_div_iff₀ (by positivity)]
  linarith only [h₀,hj]

def center (B : Box Coord) (l b u a w r t z : ℕ) (ε : ℚ) :=
  charge B l b u (a+3) (w+3)+ε + z*charge B l b u r t

def density (f : ℚ) (n : ℕ) := (720/f)*n

theorem Tested.average_bound [Infinite E]
    (h : Tested B H b u l S y e f κ)
    (hm : Margin B b u l a w S.card f κ ε)
    (hp : Prior D T y a w r t z) (hV : Stage T y a w j V)
    (hS : S ⊆ T) (hd : ∀ x ∈ S,eval (y x) D ≠ 0)
    (h₀ : 0 < strength B l b u) (i : ℕ) :
    (S.card:ℚ)*partAt H D V j z i ≤
      ∑ x ∈ S,cell (strength B l b u) (charge B l b u b u) (charge B l b u r t)
        (center B l b u a w r t z ε) (density f S.card) (e x) i j :=
  average h₀ (h.residual_bound hm hp hV hS hd i)

theorem Tested.budget (h : Tested B H b u l S y e f κ) :
    density f S.card * (∑ x ∈ S,((e x:ℚ)-1)*e x) ≤ S.card*κ := by
  have he : (∑ x ∈ S,((e x:ℚ)-1)*e x) = ((∑ x ∈ S,(e x-1)*e x:ℕ):ℚ) := by
    rw [Nat.cast_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [Nat.cast_mul,Nat.cast_sub (h.positive x hx),Nat.cast_one]
  rw [he,density]
  have hf := h.price
  refine (mul_le_mul_of_nonneg_left h.singular (by positivity : 0 ≤ (720/f)*(S.card:ℚ))).trans ?_
  exact le_of_eq (by field_simp)

end Aster71.Layers
end
end

/- AsterLayerTriangle71 -/
section
/-! Reindex the triangular sum by the power removed and the
positive excess of the layer above this power. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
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

theorem reindex_row (F : ℕ → ℚ) (hi : i ≤ N) :
    (∑ j ∈ range N,if i < j+1 then F (j+1) else 0) =
      ∑ x ∈ range (N-i),F (i+x+1) := by
  conv_lhs => rw [←Nat.add_sub_of_le hi,sum_range_add]
  rw [sum_eq_zero,zero_add]
  · exact sum_congr rfl fun x _ => if_pos (by omega)
  intro j hj
  rw [mem_range] at hj
  exact if_neg (by omega)

theorem triangle (F : ℕ → ℕ → ℚ) (hF : ∀ i j,0 ≤ F i j) (N : ℕ) :
    (∑ j ∈ range N, ∑ i ∈ range (j+1), F i (j+1)) ≤
      ∑ i ∈ range N, ∑ x ∈ range N, F i (i+x+1) := by
  have hh (j) (hj : j ∈ range N) :
      (∑ i ∈ range (j+1),F i (j+1)) =
      ∑ i ∈ range N, if i < j+1 then F i (j+1) else 0 := by
    rw [←sum_filter]
    have he : (range N).filter (fun i => i < j+1) = range (j+1) := by
      ext i
      simp only [mem_filter,mem_range]
      rw [mem_range] at hj
      omega
    rw [he]
  rw [sum_congr rfl hh,sum_comm]
  refine sum_le_sum fun i hi => ?_
  rw [reindex_row _ (le_of_lt (mem_range.mp hi))]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le _ _))
    (fun x _ _ => hF _ _)

theorem triangle_trim (F : ℕ → ℕ → ℚ) (hF : ∀ i j,0 ≤ F i j)
    (N R : ℕ) (hn : N ≤ 144500) :
    (∑ j ∈ range N, ∑ i ∈ range (min (j+1) R), F i (j+1)) ≤
      ∑ i ∈ range R, ∑ x ∈ range 144500, F i (i+x+1) := by
  have hh (j) (_ : j ∈ range N) :
      (∑ i ∈ range (min (j+1) R),F i (j+1)) =
      ∑ i ∈ range R, if i < j+1 then F i (j+1) else 0 := by
    rw [←sum_filter]
    have he : (range R).filter (fun i => i < j+1) = range (min (j+1) R) := by
      ext i
      rw [mem_filter,mem_range,mem_range]
      omega
    rw [he]
  rw [sum_congr rfl hh,sum_comm]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i ≤ N
  · rw [reindex_row _ hi]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      (fun x _ _ => hF _ _)
  rw [sum_eq_zero]
  · exact sum_nonneg fun _ _ => hF _ _
  intro j hj
  rw [mem_range] at hj
  exact if_neg (by omega)

def row (h k c Z₀ d : ℚ) (N e i : ℕ) :=
  ∑ x ∈ range N,cell h k c Z₀ d e i (i+x+1)

def bill (h k c Z₀ d : ℚ) (N e : ℕ) :=
  ∑ i ∈ range N,row h k c Z₀ d 144500 e i

def occupancy (a w b u r t z N : ℕ) :=
  ∑ j ∈ range N,roomAt a w b u r t z (j+1)

end Aster71.Layers
end
end

/- AsterPrimitive71 -/
section
/-! Discrete fourth-power primitives bound both the midpoint
estimate and the estimate at a breakpoint. No improper integral occurs. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Finset
open scoped Classical
variable {i j x n m N e : ℕ} {h k c d p q y r s z a b t : ℚ}

def fourth (y : ℚ) := (max 0 y)^4
def tail (y q : ℚ) := fourth y/(4*q)

theorem fourth_pos (y : ℚ) : 0 ≤ fourth y := by
  unfold fourth
  positivity

theorem fourth_le (y : ℚ) : fourth y ≤ y^4 := by
  unfold fourth
  rcases le_total 0 y with h|h
  · rw [max_eq_right h]
  rw [max_eq_left h,zero_pow (by decide : 4≠0)]
  positivity

theorem fourth_mono (h : y ≤ z) : fourth y ≤ fourth z :=
  pow_le_pow_left₀ (le_max_left ..) (max_le_max le_rfl h) _

theorem tail_pos (y : ℚ) (hq : 0 < q) : 0 ≤ tail y q :=
  div_nonneg (fourth_pos _) (by positivity)

theorem tail_mono (h : y ≤ z) (hq : 0 < q) : tail y q ≤ tail z q :=
  div_le_div_of_nonneg_right (fourth_mono h) (by positivity)

theorem midpoint (y : ℚ) (hq : 0 < q) :
    cube y ≤ tail (y+q/2) q - tail (y-q/2) q := by
  rcases le_total y 0 with hy|hy
  · exact le_trans (by rw [cube,max_eq_left hy,zero_pow (by decide : 3≠0)])
      (sub_nonneg.mpr (tail_mono (by linarith) hq))
  unfold tail
  rw [cube,max_eq_right hy,←sub_div,le_div_iff₀ (by positivity)]
  have hs : fourth (y+q/2) = (y+q/2)^4 := by
    rw [fourth,max_eq_right (by positivity)]
  rw [hs]
  linarith only [fourth_le (y-q/2),(show 0 ≤ q^3*y by positivity)]

theorem right_end (y : ℚ) (hq : 0 < q) :
    cube y ≤ tail (y+q) q - tail y q := by
  have hh := (cube_mono (show y ≤ y+q/2 by linarith)).trans (midpoint _ hq)
  rwa [add_sub_cancel_right,add_assoc,add_halves] at hh

theorem telescope {F P : ℕ → ℚ} (hp : ∀ n,0 ≤ P n)
    (h : ∀ n,F n ≤ P n-P (n+1)) (N : ℕ) :
    ∑ n ∈ range N,F n ≤ P 0 := by
  refine (sum_le_sum (s:=range N) (fun n _ => h n)).trans ?_
  rw [sum_range_sub']
  exact sub_le_self _ (hp _)

end Aster71.Layers
end
end

/- AsterCentered71 -/
section
/-! A row has one kink, at the multiplicity surplus times
the extracted power. The first estimate uses the ordinary and shifted
midpoint bounds on the two pieces. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Finset
open scoped Classical
variable {i j x n m N e : ℕ} {h k c d p q y r s z a b t : ℚ}

def excess (y c p : ℚ) (m x : ℕ) :=
  cube (y-c*((x:ℚ)+1)-p*(↑(x+1-m:ℕ)))

def centered (y q : ℚ) (m x : ℕ) :=
  (↑(m-x:ℕ):ℚ)*cube y + tail (y-q*((↑(x-m:ℕ):ℚ)+1/2)) q

theorem centered_step (hc : 0 ≤ c) (hq : 0 < c+p) (y : ℚ) (m x : ℕ) :
    excess y c p m x ≤ centered y (c+p) m x - centered y (c+p) m (x+1) := by
  rcases lt_or_ge x m with hx|hx
  · unfold excess centered
    rw [Nat.sub_eq_zero_of_le hx.le,Nat.sub_eq_zero_of_le (show x+1 ≤ m from hx),
      Nat.cast_zero,mul_zero,sub_zero,show m-x=m-(x+1)+1 by omega,Nat.cast_add,Nat.cast_one]
    have hh := cube_mono (sub_le_self y (show 0 ≤ c*((x:ℚ)+1) by positivity))
    linarith only [hh]
  unfold excess centered
  rw [Nat.sub_eq_zero_of_le hx,Nat.sub_eq_zero_of_le (show m ≤ x+1 by omega),Nat.cast_zero,
    zero_mul,zero_add,zero_add,show x+1-m=x-m+1 by omega,Nat.cast_add,Nat.cast_one]
  let z := y-(c+p)*((↑(x-m:ℕ):ℚ)+1)
  have h₁ : y-c*((x:ℚ)+1)-p*((↑(x-m:ℕ):ℚ)+1) ≤ z := by
    unfold z
    rw [Nat.cast_sub hx]
    linarith only [mul_nonneg hc (Nat.cast_nonneg m : (0:ℚ) ≤ _)]
  have ht := (cube_mono h₁).trans (midpoint z hq)
  convert ht using 1
  unfold z
  congr 2 <;> ring

theorem centered_sum (hc : 0 ≤ c) (hq : 0 < c+p) (y : ℚ) (m N : ℕ) :
    (∑ x ∈ range N,excess y c p m x) ≤ m*cube y+tail (y-(c+p)/2) (c+p) := by
  have hh := telescope (P:=centered y (c+p) m)
    (fun n => add_nonneg (mul_nonneg (Nat.cast_nonneg _) (cube_pos _)) (tail_pos _ hq))
    (centered_step hc hq _ _) N
  simpa [centered,div_eq_mul_inv] using hh

end Aster71.Layers
end
end

/- AsterSplitTail71 -/
section
/-! An alternative row estimate accounts for the decay along
the entire initial interval, even before the multiplicity breakpoint. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Finset
open scoped Classical
variable {i j x n m N e : ℕ} {h k c d p q y r s z a b t : ℚ}

def splitTail (y c q : ℚ) (m x : ℕ) :=
  tail (y-c*min x m) c-tail (y-c*m) c+tail (y-c*m-q*(↑(x-m:ℕ))) q

theorem splitTail_nonneg (hc : 0 < c) (hq : 0 < q) (y : ℚ) (m x : ℕ) :
    0 ≤ splitTail y c q m x := by
  have he : (((min x m):ℕ):ℚ) ≤ m := Nat.cast_le.mpr (min_le_right _ _)
  exact add_nonneg (sub_nonneg.mpr (tail_mono
    (sub_le_sub_left (mul_le_mul_of_nonneg_left he hc.le) y) hc)) (tail_pos _ hq)

theorem splitTail_step (hc : 0 < c) (hq : 0 < c+p) (y : ℚ) (m x : ℕ) :
    excess y c p m x ≤ splitTail y c (c+p) m x - splitTail y c (c+p) m (x+1) := by
  rcases lt_or_ge x m with hx|hx
  · unfold excess splitTail
    have hx' : x+1 ≤ m := hx
    rw [min_eq_left hx.le,min_eq_left hx',Nat.sub_eq_zero_of_le hx.le,Nat.sub_eq_zero_of_le hx',
      Nat.cast_zero,mul_zero,sub_zero,Nat.cast_add,Nat.cast_one]
    have hh := right_end (y-c*((x:ℚ)+1)) hc
    rw [show y-c*((x:ℚ)+1)+c=y-c*x by ring] at hh
    linarith only [hh]
  unfold excess splitTail
  rw [min_eq_right hx,min_eq_right (show m ≤ x+1 by omega),sub_self,zero_add,zero_add,
    show x+1-m=x-m+1 by omega,Nat.cast_add,Nat.cast_one,Nat.cast_sub hx]
  have hh := right_end (y-c*((x:ℚ)+1)-p*((x:ℚ)-m+1)) hq
  exact hh.trans_eq (by congr 2 <;> ring)

theorem splitTail_sum (hc : 0 < c) (hq : 0 < c+p) (y : ℚ) (m N : ℕ) :
    (∑ x ∈ range N,excess y c p m x) ≤
      fourth y/(4*c)-p*fourth (y-c*m)/(4*c*(c+p)) := by
  have hh := telescope (splitTail_nonneg hc hq y m) (splitTail_step hc hq _ _) N
  apply hh.trans_eq
  simp only [splitTail,tail,Nat.zero_min,Nat.zero_sub,Nat.cast_zero,mul_zero,sub_zero]
  field_simp
  ring

end Aster71.Layers
end
end

/- AsterRowCost71 -/
section
/-! Rewrite one row of the triangular sum in terms of the
two row estimates, with all numerical denominators displayed. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Finset
open scoped Classical
variable {i j x n m N e : ℕ} {h k c d p q y r s z a b t : ℚ}

theorem row_eq (he : 1 ≤ e) (h k c z d : ℚ) (N i : ℕ) :
    row h k c z d N e i =
      (∑ x ∈ range N,excess (z-i*(k+c)) c (e*d) (i*(e-1)) x)/(6*720*h^2) := by
  rw [row,sum_div]
  refine sum_congr rfl fun x _ => ?_
  unfold cell scaled debt excess
  rw [show i+x+1-i*e=x+1-i*(e-1) by
    have h₀ : i*e=i*(e-1)+i := by rw [←mul_add_one,Nat.sub_add_cancel he]
    omega]
  push_cast
  congr 2
  ring

theorem row_centered (he : 1 ≤ e) (hc : 0 ≤ c) (hd : 0 < d) (h k z : ℚ) (N i : ℕ) :
    row h k c z d N e i ≤
      ((e:ℚ)-1)*i*cube (z-i*(k+c))/(6*720*h^2) +
      fourth (z-(c+d)/2-i*(k+c))/(24*720*h^2*(c+e*d)) := by
  have he' : (1:ℚ) ≤ e := by exact_mod_cast he
  have hq : 0 < c+e*d := by positivity
  rw [row_eq he]
  refine (div_le_div_of_nonneg_right (centered_sum hc hq _ _ _) (by positivity)).trans ?_
  have h₁ := mul_le_mul_of_nonneg_right he' hd.le
  have h₂ := tail_mono
    (show z-i*(k+c)-(c+e*d)/2 ≤ z-(c+d)/2-i*(k+c) by linarith only [h₁]) hq
  refine (div_le_div_of_nonneg_right (add_le_add le_rfl h₂) (by positivity)).trans_eq ?_
  rw [Nat.cast_mul,Nat.cast_sub he,Nat.cast_one,tail]
  by_cases hh : h=0
  · simp [hh]
  field_simp
  ring

theorem row_split (he : 1 ≤ e) (hc : 0 < c) (hd : 0 < d)
    (hh : 0 < h) (k z : ℚ) (N i : ℕ) :
    row h k c z d N e i ≤
      fourth (z-i*(k+c))/(24*720*h^2*c) -
      (e*d)*fourth (z-i*(k+e*c))/(24*720*h^2*c*(c+e*d)) := by
  have hq : 0 < c+e*d := by positivity
  rw [row_eq he]
  refine (div_le_div_of_nonneg_right (splitTail_sum hc hq _ _ _) (by positivity)).trans_eq ?_
  rw [Nat.cast_mul,Nat.cast_sub he,Nat.cast_one,
    show z-i*(k+c)-c*(i*((e:ℚ)-1))=z-i*(k+e*c) by ring]
  field_simp
  ring

end Aster71.Layers
end
end

/- AsterLayerBill71 -/
section
/-! Closed sums of the two row estimates. The first moment
with respect to row index is recovered from the cubic and quartic sums. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Finset
open scoped Classical
variable {i j x n m N e : ℕ} {h k c d p q y r s z a b t : ℚ}

def powers (z k : ℚ) (N m : ℕ) := ∑ i ∈ range N,(max 0 (z-i*k))^m

def gross (h z k : ℚ) (N : ℕ) := powers z k N 4/(24*720*h^2)

def premium (h z k : ℚ) (N : ℕ) :=
  (z*powers z k N 3-powers z k N 4)/(6*720*k*h^2)

def basic (h z k q : ℚ) (N : ℕ) := gross h (z-q/2) k N / q

theorem gross_pos (h z k : ℚ) (N : ℕ) : 0 ≤ gross h z k N :=
  div_nonneg (sum_nonneg fun _ _ => fourth_pos _) (by positivity)

theorem moment (hk : 0 < k) (z : ℚ) (N : ℕ) :
    ∑ i ∈ range N,(i:ℚ)*cube (z-i*k) =
      (z*powers z k N 3-powers z k N 4)/k := by
  unfold powers
  rw [eq_div_iff hk.ne',sum_mul,mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold cube
  rcases le_total 0 (z-i*k) with h|h
  · rw [max_eq_right h];ring
  rw [max_eq_left h];ring

theorem premium_pos (hk : 0 < k) (z h : ℚ) (N : ℕ) : 0 ≤ premium h z k N := by
  have he := (eq_div_iff hk.ne').mp (moment hk z N)
  rw [premium,←he]
  exact div_nonneg (mul_nonneg (sum_nonneg (fun _ _ =>
    mul_nonneg (Nat.cast_nonneg _) (cube_pos _))) hk.le) (by positivity)

theorem bill_centered (he : 1 ≤ e) (hc : 0 ≤ c) (hd : 0 < d)
    (hh : 0 < h) (hk : 0 < k+c) (z : ℚ) (N : ℕ) :
    bill h k c z d N e ≤
      ((e:ℚ)-1)*premium h z (k+c) N + basic h z (k+c) (c+d) N * (c+d)/(c+e*d) := by
  have hq : 0 < c+e*d := by positivity
  refine (sum_le_sum (s:=range N) (fun i _ => row_centered he hc hd h k z 144500 i)).trans_eq ?_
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
  refine (sum_le_sum (s:=range N) (fun i _ => row_split he hc hd hh k z 144500 i)).trans_eq ?_
  rw [sum_sub_distrib,←sum_div,←sum_div,←mul_sum]
  unfold gross
  rw [show (∑ i ∈ range N,fourth (z-i*(k+c)))=powers z (k+c) N 4 from rfl,
      show (∑ i ∈ range N,fourth (z-i*(k+e*c)))=powers z (k+e*c) N 4 from rfl]
  generalize powers z (k+c) N 4 = x₁
  generalize powers z (k+e*c) N 4 = x₂
  field_simp

end Aster71.Layers
end
end

/- AsterLayerPremium71 -/
section
/-! Two uniform ways to pay for the excess at a singular
sample. The second completes a square before averaging. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Finset
open scoped Classical
variable {i j x n m N e : ℕ} {h k c d p q y r s z a b t : ℚ}

def Bound (h k c z d : ℚ) (N m : ℕ) (a t : ℚ) :=
  0 ≤ t ∧ ∀ e : ℕ,1 ≤ e → e ≤ m → bill h k c z d N e ≤ a+((e:ℚ)-1)*e*t

theorem square_bound {A B q E : ℚ} (ht : 0 ≤ t) (hb : 0 ≤ B)
    (he : 0 ≤ E) (hq : 0 < q)
    (h : A^2*q ≤ 4*B*t*E) : A ≤ E*t+B/q := by
  have h₁ := mul_le_mul_of_nonneg_right h hq.le
  have h₂ : (A*q)^2 ≤ (E*t*q+B)^2 := by
    linarith only [h₁,sq_nonneg (E*t*q-B)]
  have h₄ : A*q ≤ E*t*q+B := by
    by_cases hA : A*q < 0
    · exact hA.le.trans (by positivity)
    exact (sq_le_sq₀ (le_of_not_gt hA) (by positivity)).mp h₂
  rw [←sub_le_iff_le_add',le_div_iff₀ hq]
  linarith only [h₄]

theorem excess_bound {A B E : ℚ}
    (hc : 0 ≤ c) (hd : 0 < d) (he : 1 ≤ E) (ht : 0 ≤ t) (hb : 0 ≤ B)
    (h : A ≤ t ∨ A^2*(c+d) ≤ 4*B*t*d) :
    (E-1)*A+B*(c+d)/(c+E*d) ≤ B+(E-1)*E*t := by
  have hq : 0 < c+E*d := by positivity
  have h₀ : A ≤ E*t+(B*d)/(c+E*d) := by
    rcases h with h|h
    · exact h.trans ((le_mul_of_one_le_left ht he).trans (le_add_of_nonneg_right (by positivity)))
    apply square_bound ht (by positivity) (by positivity) hq
    have h₁ := mul_le_mul_of_nonneg_left h (show 0 ≤ E by positivity)
    have h₂ := mul_le_mul_of_nonneg_left (show c+E*d ≤ E*(c+d) by
      linarith only [mul_le_mul_of_nonneg_right he hc]) (sq_nonneg A)
    linarith only [h₁,h₂]
  refine (add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr he)) le_rfl).trans_eq ?_
  field_simp
  ring

theorem centered_bound (hc : 0 ≤ c) (hd : 0 < d) (hh : 0 < h) (hk : 0 < k+c)
    (ht : 0 ≤ t)
    (hp : premium h z (k+c) N ≤ t ∨
      (premium h z (k+c) N)^2*(c+d) ≤ 4*basic h z (k+c) (c+d) N*t*d) (m : ℕ) :
    Bound h k c z d N m (basic h z (k+c) (c+d) N) t := by
  refine ⟨ht,fun e he _ => ?_⟩
  exact (bill_centered he hc hd hh hk z N).trans (excess_bound hc hd
    (by exact_mod_cast he) ht (div_nonneg (gross_pos ..) (by positivity)) hp)

end Aster71.Layers
end
end

/- AsterGrossChord71 -/
section
/-! The marginal saving from increasing the order controls all larger orders. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Finset
open scoped Classical
variable {i j x n m N e : ℕ} {h k c d p q y r s z a b t : ℚ}

theorem support_fourth (hp : 0 ≤ p) (x : ℚ) :
    4*p^3*x - 3*p^4 ≤ fourth x := by
  unfold fourth
  rcases le_total x 0 with hx|hx
  · rw [max_eq_left hx,zero_pow (by decide : 4≠0)]
    exact sub_nonpos_of_le ((mul_nonpos_of_nonneg_of_nonpos (by positivity) hx).trans
      (by positivity))
  rw [max_eq_right hx]
  have hh : 0 ≤ (x-p)^2*(x^2+2*p*x+3*p^2) := by positivity
  linarith only [hh]

theorem contact_fourth (x : ℚ) :
    4*(max 0 x)^3*x - 3*(max 0 x)^4 = fourth x := by
  unfold fourth
  rcases le_total x 0 with hx|hx
  · rw [max_eq_left hx];ring
  rw [max_eq_right hx];ring

theorem fourth_chord (hp : 1 ≤ p) (hq : p ≤ q) (x : ℚ) :
    (p-1)*(fourth (x-c) - fourth (x-q*c)) ≤
      (q-1)*(fourth (x-c) - fourth (x-p*c)) := by
  have hh := mul_le_mul_of_nonneg_left
    (support_fourth (le_max_left 0 (x-p*c)) (x-c)) (sub_nonneg.mpr hq)
  have hg := mul_le_mul_of_nonneg_left
    (support_fourth (le_max_left 0 (x-p*c)) (x-q*c)) (sub_nonneg.mpr hp)
  have he := congrArg (fun t : ℚ => (q-1)*t) (contact_fourth (x-p*c))
  linarith only [hh,hg,he]

theorem gross_chord (hp : 1 ≤ p) (hq : p ≤ q) (h z k c : ℚ) (N : ℕ) :
    (p-1)*(gross h z (k+c) N - gross h z (k+q*c) N) ≤
      (q-1)*(gross h z (k+c) N - gross h z (k+p*c) N) := by
  unfold gross powers
  rw [←sub_div,←sub_div,←mul_div_assoc,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [←sum_sub_distrib,←sum_sub_distrib,mul_sum,mul_sum]
  refine sum_le_sum fun j _ => ?_
  have ht := fourth_chord (c:=(j:ℚ)*c) hp hq (z-j*k)
  rw [show z-j*k-j*c = z-j*(k+c) by ring,
      show z-j*k-q*(j*c) = z-j*(k+q*c) by ring,
      show z-j*k-p*(j*c) = z-j*(k+p*c) by ring] at ht
  exact ht

end Aster71.Layers
end
end

/- AsterGrossSplit71 -/
section
/-! Singular samples of order at least m are paid for by a single quartic comparison. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Finset
open scoped Classical
variable {i j x n m N e : ℕ} {h k c d p q y r s z a b t : ℚ}

theorem gross_tail (hc : 0 < c) (hd : 0 < d) (hp : 1 < p) (hq : p ≤ q) (ht : 0 ≤ t)
    (h₀ : d*(gross h z (k+c) N-gross h z (k+p*c) N) ≤ t*c*(c+d)*p*(p-1)) :
    d*(gross h z (k+c) N/(c+d)-q*gross h z (k+q*c) N/(c+q*d)) ≤ t*c*q*(q-1) := by
  have hq' : 1 ≤ q := hp.le.trans hq
  have ha := gross_pos h z (k+q*c) N
  have hb : gross h z (k+q*c) N/(c+d) ≤ q*gross h z (k+q*c) N/(c+q*d) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq' ha) hc.le
    linarith only [hh]
  refine (mul_le_mul_of_nonneg_left (sub_le_sub_left hb _) hd.le).trans ?_
  rw [←sub_div,←mul_div_assoc,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hp)
  have h₁ := mul_le_mul_of_nonneg_left (gross_chord hp.le hq h z k c N) hd.le
  have h₂ := mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hq')
  have h₃ := mul_le_mul_of_nonneg_left hq
    (show 0 ≤ t*c*(c+d)*(q-1)*(p-1) by
      have := sub_nonneg.mpr hq'
      have := sub_nonneg.mpr hp.le
      positivity)
  linarith only [h₁,h₂,h₃]

theorem split_price {A B : ℚ} (hc : 0 < c) (hd : 0 < d) (hq : 1 ≤ q)
    (h₀ : d*(A/(c+d)-q*B/(c+q*d)) ≤ t*c*q*(q-1)) :
    A/c-q*d*B/(c*(c+q*d)) ≤ A/(c+d)+(q-1)*q*t := by
  have hp : 0 < c+q*d := by positivity
  have hg : 0 < c+d := by positivity
  have he : A/c-q*d*B/(c*(c+q*d)) = A/(c+d)+d*(A/(c+d)-q*B/(c+q*d))/c := by
    field_simp
    ring
  rw [he]
  exact add_le_add le_rfl ((div_le_iff₀ hc).mpr (by linarith only [h₀]))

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

end Aster71.Layers
end
end

/- AsterValid71 -/
section
/-! A uniform test over all sample multiplicity distributions. Anchor values can be combined without recomputing an interior optimum. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Finset
open scoped Classical
variable {i j x n m N e : ℕ} {h k c d p q y r s z a b t : ℚ}

variable {A κ σ : ℚ}


def meanDebt {J : Type} (S : Finset J) (w : J → ℕ) (i j : ℕ) :=
  (∑ x ∈ S, debt j i (w x))/(S.card:ℚ)

def meanCell {J : Type} (h k c z d : ℚ) (S : Finset J) (w : J → ℕ) (i j : ℕ) :=
  scaled h (z-i*k-j*c-d*meanDebt S w i j)

def meanBill {J : Type} (h k c z d : ℚ) (N : ℕ) (S : Finset J) (w : J → ℕ) :=
  ∑ i ∈ range N,∑ j ∈ range 144500,meanCell h k c z d S w i (i+j+1)

theorem mean_bill_le {J : Type} (S : Finset J) (w : J → ℕ) (hS : S.Nonempty)
    (h k c z d : ℚ) (N : ℕ) :
    (S.card:ℚ)*meanBill h k c z d N S w ≤ ∑ x ∈ S,bill h k c z d N (w x) := by
  have hs : (0:ℚ) < S.card := Nat.cast_pos.mpr (card_pos.mpr hS)
  unfold bill row meanBill
  rw [mul_sum,sum_comm (s:=S)]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum,sum_comm (s:=S)]
  refine sum_le_sum fun j _ => ?_
  generalize i+j+1 = l
  have he : ∑ x ∈ S,(z-i*k-l*c-d*debt l i (w x)) =
      (S.card:ℚ)*(z-i*k-l*c-d*meanDebt S w i l) := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,←mul_sum,meanDebt]
    field_simp
  unfold meanCell cell scaled
  rw [←sum_div,←mul_div_assoc]
  exact div_le_div_of_nonneg_right (jensen _ _ _ he) (by positivity)

def Valid (h k c z d : ℚ) (N m : ℕ) (A κ σ : ℚ) : Prop :=
  ∀ {J : Type} (S : Finset J) (w : J → ℕ), S.Nonempty →
    (∀ x ∈ S,1 ≤ w x ∧ w x ≤ m) →
    d*(∑ x ∈ S,((w x:ℚ)-1)*w x) ≤ S.card*κ →
    A + meanBill h k c z d N S w < σ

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
  apply lt_of_mul_lt_mul_left _ h₀.le
  linarith only [hl,h₁,mul_lt_mul_of_pos_left ht h₀,mean_bill_le S w hS h k c z d N]

theorem strict_blend (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p+q = 1)
    (hr : r < z) (ht : t < z) : p*r+q*t < z := by
  have he := congrArg (fun y => y*z) hs
  rcases hp.eq_or_lt with hh|hh
  · subst p
    simp only [zero_add] at hs
    simpa [hs] using ht
  linarith only [he,mul_lt_mul_of_pos_left hr hh,mul_le_mul_of_nonneg_left ht.le hq]

variable {h₁ k₁ c₁ z₁ A₁ h₂ k₂ c₂ z₂ A₂ : ℚ}

theorem Valid.blend (h₀ : Valid h₁ k₁ c₁ z₁ d N m A₁ κ σ)
    (h₃ : Valid h₂ k₂ c₂ z₂ d N m A₂ κ σ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p+q = 1)
    (hh : 0 < h) (ha : 0 < h₁) (hb : 0 < h₂)
    (eh : h = p*h₁+q*h₂) (ek : k = p*k₁+q*k₂)
    (ec : c = p*c₁+q*c₂) (ez : z = p*z₁+q*z₂)
    (eA : A ≤ p*A₁+q*A₂) :
    Valid h k c z d N m A κ σ := by
  intro J S w hS hw hbudget
  have h₄ : meanBill h k c z d N S w ≤
      p*meanBill h₁ k₁ c₁ z₁ d N S w + q*meanBill h₂ k₂ c₂ z₂ d N S w := by
    unfold meanBill meanCell
    rw [mul_sum,mul_sum,←sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum,mul_sum,←sum_add_distrib]
    refine sum_le_sum fun j _ => scaled_chord hp hq hh ha hb eh ?_
    rw [ez,ek,ec]
    linarith only [congrArg (fun y => y*d*meanDebt S w i (i+j+1)) hs]
  have h₅ := strict_blend hp hq hs (h₀ S w hS hw hbudget) (h₃ S w hS hw hbudget)
  linarith only [h₄,h₅,eA]

end Aster71.Layers
end
end

/- AsterSupply71 -/
section
/-! Interface to physical interpolation. At each multiplicity
level retain the span of its physical rows and the sum of these ranks. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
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

theorem layer [Infinite E] {L : ℕ} (hl : 0 < L) (hb : L ≤ b)
    (hd : Tested B H b u l S y e f κ)
    (hp : Prior D T y a w r t z) (hS : S ⊆ T) (hD : ∀ x ∈ S,eval (y x) D ≠ 0)
    (hm : Margin B b u l a w S.card f κ ε)
    (hS₀ : S.Nonempty) (hh : 0 < strength B l b u) (hj : j < N) :
    finrank E (h.spaces j) ≤
      roomAt a w b u r t z (j+1) +
      ∑ i ∈ range (min (j+1) (depthBound a r z L)),
        meanCell (strength B l b u) (charge B l b u b u) (charge B l b u r t)
          (center B l b u a w r t z ε) (density f S.card) S e i (j+1) := by
  have hH : TypeCap H b u := by
    have h₁ := hd.model.degree
    have h₂ := hd.model.index
    rw [hd.model.room.first,one_weight] at h₁
    rw [hd.model.room.second] at h₂
    exact ⟨hd.model.prime,h₁,h₂⟩
  refine (Nat.cast_le.mpr ((h.proper j hj).rank_trim hp hH hl hb)).trans ?_
  rw [Nat.cast_add,Nat.cast_sum]
  refine add_le_add le_rfl (sum_le_sum fun i _ => ?_)
  have hs : (0:ℚ) < S.card := Nat.cast_pos.mpr (card_pos.mpr hS₀)
  have hdens : density f S.card * meanDebt S e i (j+1) =
      (720/f)*((∑ x ∈ S,((j+1)-i*e x)*e x:ℕ):ℚ) := by
    unfold density meanDebt debt
    rw [←Nat.cast_sum]
    field_simp
  unfold meanCell scaled center
  rw [hdens,le_div_iff₀ (by positivity),mul_comm]
  exact hd.residual_bound hm hp (h.proper j hj) hS hD i

theorem account [Infinite E] {L : ℕ} (hl : 0 < L) (hb : L ≤ b) (hn : N ≤ 144500)
    (hd : Tested B H b u l S y e f κ)
    (hp : Prior D T y a w r t z) (hS : S ⊆ T) (hD : ∀ x ∈ S,eval (y x) D ≠ 0)
    (hm : Margin B b u l a w S.card f κ ε)
    (hS₀ : S.Nonempty) (hh : 0 < strength B l b u) :
    σ ≤ occupancy a w b u r t z N +
      meanBill (strength B l b u) (charge B l b u b u) (charge B l b u r t)
        (center B l b u a w r t z ε) (density f S.card) (depthBound a r z L) S e := by
  have h₀ := sum_le_sum (s:=range N) fun j hj =>
    h.layer hl hb hd hp hS hD hm hS₀ hh (mem_range.mp hj)
  rw [sum_add_distrib,←Nat.cast_sum,←Nat.cast_sum] at h₀
  have h₁ := triangle_trim
    (meanCell (strength B l b u) (charge B l b u b u) (charge B l b u r t)
      (center B l b u a w r t z ε) (density f S.card) S e)
    (fun i j => scaled_pos ..) N (depthBound a r z L) hn
  unfold meanBill occupancy
  exact h.lower.trans (h₀.trans (add_le_add le_rfl h₁))

end Supply
end Aster71.Layers
end
end

end
end UnitArc019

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
    (hR : R ∈ G) (hpR : Prime R) (hdeg : R.totalDegree ≤ 229)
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
  obtain ⟨hc,hc'⟩ := h.slim_long hj rfl hreg' h₁ h₂ hr (by omega) hr.ceiling hs hv (by omega) hl hp hd (hg.trans (by norm_num)) hle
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

section UnitArc117
set_option autoImplicit false
set_option linter.unusedSectionVars false
/- AsterPoleHigh71 -/
section
/-! Extra two-dimensional rate for a short regular scalar hypersurface
of derivative index six through ten. The rank bound only needs a
strict upper estimate for the leading coefficient. We take eleven
tenths of that coefficient to keep the ambient bound uniform. -/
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

open MvPolynomial
variable {b₀ w₀ : ℕ}

/-- A surface rate is valid if the tangent test fits in the reserve assigned to it. -/
structure ReserveFresh (r : Rate) (d b s price extra steps : ℕ) : Prop where
  upper : (r.c+1)*(r.surface+extra) ≤ price^2
  room : r.wt d + steps ≤ (r.x-18768)*(r.surface+extra)
  size : steps < 2130706433
  positive : 0 < steps
  tangent : b*((37236*37236+2*37236)*s) ≤ steps*83000

def freshRate (b s : ℕ) := if b ≤ 10 ∧ s ≤ 18 then 87841 else if b ≤ 11 ∧ s ≤ 20 then 87867 else if b ≤ 12 ∧ s ≤ 22 then 87894 else if b ≤ 13 ∧ s ≤ 24 then 87925 else if b ≤ 14 ∧ s ≤ 26 then 87957 else if b ≤ 25 ∧ s ≤ 48 then 88520 else if b ≤ 28 ∧ s ≤ 54 then 88759 else if b ≤ 29 ∧ s ≤ 56 then 88789 else if b ≤ 30 ∧ s ≤ 58 then 88895 else if b ≤ 31 ∧ s ≤ 60 then 89002 else if b ≤ 32 ∧ s ≤ 62 then 89114 else if b ≤ 33 ∧ s ≤ 64 then 89229 else if b ≤ 34 ∧ s ≤ 66 then 89348 else if b ≤ 35 ∧ s ≤ 68 then 89469 else if b ≤ 36 ∧ s ≤ 70 then 89595 else if b ≤ 37 ∧ s ≤ 72 then 89724 else if b ≤ 38 ∧ s ≤ 74 then 89856 else 89991

theorem freshRate_floor (b s : ℕ) : 87841 ≤ freshRate b s := by
  unfold freshRate
  by_cases h : b ≤ 10 ∧ s ≤ 18
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  by_cases h : b ≤ 11 ∧ s ≤ 20
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  by_cases h : b ≤ 12 ∧ s ≤ 22
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  by_cases h : b ≤ 13 ∧ s ≤ 24
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  by_cases h : b ≤ 14 ∧ s ≤ 26
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  by_cases h : b ≤ 25 ∧ s ≤ 48
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  by_cases h : b ≤ 28 ∧ s ≤ 54
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  by_cases h : b ≤ 29 ∧ s ≤ 56
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  by_cases h : b ≤ 30 ∧ s ≤ 58
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  by_cases h : b ≤ 31 ∧ s ≤ 60
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  by_cases h : b ≤ 32 ∧ s ≤ 62
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  by_cases h : b ≤ 33 ∧ s ≤ 64
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  by_cases h : b ≤ 34 ∧ s ≤ 66
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  by_cases h : b ≤ 35 ∧ s ≤ 68
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  by_cases h : b ≤ 36 ∧ s ≤ 70
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  by_cases h : b ≤ 37 ∧ s ≤ 72
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  by_cases h : b ≤ 38 ∧ s ≤ 74
  · rw [if_pos h] <;> decide
  rw [if_neg h]
  decide

theorem reserve_fresh_wide (hr : r.Valid b.d) (hb : b₀ ≤ 39) (hs : s ≤ 76) :
    ∃ extra steps, ReserveFresh r b.d b₀ s (freshRate b₀ s) extra steps := by
  have hc := hr.bounds.2.2.2.2.1
  have hp := hr.charges.2.2.1
  -- Interpolate the zero surcharge and the reserved 21 million steps.
  unfold freshRate
  by_cases h : b₀ ≤ 10 ∧ s ≤ 18
  · rw [if_pos h]
    refine ⟨171,3007072,?_,?_,by decide,by decide,?_⟩
    · rw [Nat.mul_add]
      omega
    · have h₁ := hr.charges.1
      rw [Nat.mul_comm r.surface] at h₁
      have h₂ := hr.fresh_cost
      rw [Nat.mul_add] at h₂ ⊢
      omega
    · exact (Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans (by decide)
  rw [if_neg h]
  by_cases h : b₀ ≤ 11 ∧ s ≤ 20
  · rw [if_pos h]
    refine ⟨209,3675310,?_,?_,by decide,by decide,?_⟩
    · rw [Nat.mul_add]
      omega
    · have h₁ := hr.charges.1
      rw [Nat.mul_comm r.surface] at h₁
      have h₂ := hr.fresh_cost
      rw [Nat.mul_add] at h₂ ⊢
      omega
    · exact (Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans (by decide)
  rw [if_neg h]
  by_cases h : b₀ ≤ 12 ∧ s ≤ 22
  · rw [if_pos h]
    refine ⟨250,4410372,?_,?_,by decide,by decide,?_⟩
    · rw [Nat.mul_add]
      omega
    · have h₁ := hr.charges.1
      rw [Nat.mul_comm r.surface] at h₁
      have h₂ := hr.fresh_cost
      rw [Nat.mul_add] at h₂ ⊢
      omega
    · exact (Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans (by decide)
  rw [if_neg h]
  by_cases h : b₀ ≤ 13 ∧ s ≤ 24
  · rw [if_pos h]
    refine ⟨296,5212258,?_,?_,by decide,by decide,?_⟩
    · rw [Nat.mul_add]
      omega
    · have h₁ := hr.charges.1
      rw [Nat.mul_comm r.surface] at h₁
      have h₂ := hr.fresh_cost
      rw [Nat.mul_add] at h₂ ⊢
      omega
    · exact (Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans (by decide)
  rw [if_neg h]
  by_cases h : b₀ ≤ 14 ∧ s ≤ 26
  · rw [if_pos h]
    refine ⟨345,6080968,?_,?_,by decide,by decide,?_⟩
    · rw [Nat.mul_add]
      omega
    · have h₁ := hr.charges.1
      rw [Nat.mul_comm r.surface] at h₁
      have h₂ := hr.fresh_cost
      rw [Nat.mul_add] at h₂ ⊢
      omega
    · exact (Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans (by decide)
  rw [if_neg h]
  by_cases h : b₀ ≤ 25 ∧ s ≤ 48
  · rw [if_pos h]
    refine ⟨1190,21000000,?_,hr.fresh_cost,by decide,by decide,?_⟩
    · rw [Nat.mul_add]
      omega
    · exact (Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans (by decide)
  rw [if_neg h]
  by_cases h : b₀ ≤ 28 ∧ s ≤ 54
  · rw [if_pos h]
    refine ⟨1550,25400000,?_,?_,by decide,by decide,?_⟩
    · rw [Nat.mul_add]
      omega
    · have h₁ := hr.fresh_cost
      have h₂ := hr.bounds.2.1
      rw [Nat.mul_add] at h₁ ⊢
      omega
    · exact (Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans (by decide)
  rw [if_neg h]
  by_cases h : b₀ ≤ 29 ∧ s ≤ 56
  · rw [if_pos h]
    refine ⟨1691,27130470,?_,?_,by decide,by decide,?_⟩
    · rw [Nat.mul_add]
      omega
    · have h₁ := hr.fresh_cost
      have h₂ := hr.bounds.2.1
      rw [Nat.mul_add] at h₁ ⊢
      omega
    · exact (Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans (by decide)
  rw [if_neg h]
  by_cases h : b₀ ≤ 30 ∧ s ≤ 58
  · rw [if_pos h]
    refine ⟨1850,29068360,?_,?_,by decide,by decide,?_⟩
    · rw [Nat.mul_add]
      omega
    · have h₁ := hr.fresh_cost
      have h₂ := hr.bounds.2.1
      rw [Nat.mul_add] at h₁ ⊢
      omega
    · exact (Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans (by decide)
  rw [if_neg h]
  by_cases h : b₀ ≤ 31 ∧ s ≤ 60
  · rw [if_pos h]
    refine ⟨2013,31073075,?_,?_,by decide,by decide,?_⟩
    · rw [Nat.mul_add]
      omega
    · have h₁ := hr.fresh_cost
      have h₂ := hr.bounds.2.1
      rw [Nat.mul_add] at h₁ ⊢
      omega
    · exact (Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans (by decide)
  rw [if_neg h]
  by_cases h : b₀ ≤ 32 ∧ s ≤ 62
  · rw [if_pos h]
    refine ⟨2183,33144613,?_,?_,by decide,by decide,?_⟩
    · rw [Nat.mul_add]
      omega
    · have h₁ := hr.fresh_cost
      have h₂ := hr.bounds.2.1
      rw [Nat.mul_add] at h₁ ⊢
      omega
    · exact (Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans (by decide)
  rw [if_neg h]
  by_cases h : b₀ ≤ 33 ∧ s ≤ 64
  · rw [if_pos h]
    refine ⟨2357,35282975,?_,?_,by decide,by decide,?_⟩
    · rw [Nat.mul_add]
      omega
    · have h₁ := hr.fresh_cost
      have h₂ := hr.bounds.2.1
      rw [Nat.mul_add] at h₁ ⊢
      omega
    · exact (Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans (by decide)
  rw [if_neg h]
  by_cases h : b₀ ≤ 34 ∧ s ≤ 66
  · rw [if_pos h]
    refine ⟨2538,37488161,?_,?_,by decide,by decide,?_⟩
    · rw [Nat.mul_add]
      omega
    · have h₁ := hr.fresh_cost
      have h₂ := hr.bounds.2.1
      rw [Nat.mul_add] at h₁ ⊢
      omega
    · exact (Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans (by decide)
  rw [if_neg h]
  by_cases h : b₀ ≤ 35 ∧ s ≤ 68
  · rw [if_pos h]
    refine ⟨2723,39760171,?_,?_,by decide,by decide,?_⟩
    · rw [Nat.mul_add]
      omega
    · have h₁ := hr.fresh_cost
      have h₂ := hr.bounds.2.1
      rw [Nat.mul_add] at h₁ ⊢
      omega
    · exact (Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans (by decide)
  rw [if_neg h]
  by_cases h : b₀ ≤ 36 ∧ s ≤ 70
  · rw [if_pos h]
    refine ⟨2914,42099004,?_,?_,by decide,by decide,?_⟩
    · rw [Nat.mul_add]
      omega
    · have h₁ := hr.fresh_cost
      have h₂ := hr.bounds.2.1
      rw [Nat.mul_add] at h₁ ⊢
      omega
    · exact (Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans (by decide)
  rw [if_neg h]
  by_cases h : b₀ ≤ 37 ∧ s ≤ 72
  · rw [if_pos h]
    refine ⟨3111,44504662,?_,?_,by decide,by decide,?_⟩
    · rw [Nat.mul_add]
      omega
    · have h₁ := hr.fresh_cost
      have h₂ := hr.bounds.2.1
      rw [Nat.mul_add] at h₁ ⊢
      omega
    · exact (Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans (by decide)
  rw [if_neg h]
  by_cases h : b₀ ≤ 38 ∧ s ≤ 74
  · rw [if_pos h]
    refine ⟨3313,46977143,?_,?_,by decide,by decide,?_⟩
    · rw [Nat.mul_add]
      omega
    · have h₁ := hr.fresh_cost
      have h₂ := hr.bounds.2.1
      rw [Nat.mul_add] at h₁ ⊢
      omega
    · exact (Nat.mul_le_mul h.1 (Nat.mul_le_mul_left _ h.2)).trans (by decide)
  rw [if_neg h]
  refine ⟨3520,49516448,?_,?_,by decide,by decide,?_⟩
  · rw [Nat.mul_add]
    omega
  · have h₁ := hr.fresh_cost
    have h₂ := hr.bounds.2.1
    rw [Nat.mul_add] at h₁ ⊢
    omega
  · exact (Nat.mul_le_mul hb (Nat.mul_le_mul_left _ hs)).trans (by decide)

theorem reserve_fresh (hr : r.Valid b.d) (hb : b₀ ≤ 28) (hs : s ≤ 54) :
    ∃ extra steps, ReserveFresh r b.d b₀ s (freshRate b₀ s) extra steps :=
  reserve_fresh_wide hr (hb.trans (by decide)) (hs.trans (by decide))

variable {steps extra price : ℕ}

theorem ReserveFresh.money (h : ReserveFresh r b.d b₀ s price extra steps) :
    ((r.c+1:ℚ)/l)*((↑(r.surface+extra:ℕ):ℚ)/l) ≤ (price:ℚ)^2/(l:ℚ)^2 := by
  rw [div_mul_div_comm,pow_two (l:ℚ)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast h.upper

theorem Heavy.weakerFresh {c : ℚ} (h : Heavy B₀ D T j₀ s v₀ l c (r.surface+extra)) :
    Heavy B₀ D T j₀ s v₀ l c r.surface := by
  refine ⟨h.prime,h.dim_eq,h.sites,h.scale,h.left,h.right,h.pos,h.curves,?_⟩
  intro h'
  apply h.excess
  exact cap_mono h' (fun _ => le_rfl) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (Nat.le_add_right _ _)) (by positivity)) h.pos) (coeff_nonneg h.dim_eq.le))

theorem Heavy.poleFresh [CharP E 2130706433]
    (spec : ReserveFresh r b.d b₀ s price extra steps)
    (h : Heavy B₀ D T j₀ s v₀ l ((r.c+1:ℚ)/l) (r.surface+extra))
    (hr : r.Valid b.d) (hn : 2*r.x ≤ n)
    (hJ : JetData f ι u d j₀ T 3 n)
    (hm : ∀ z ∈ T,(scalarMotion d R).Regular d (j₀ z))
    (hs : Speeds B₀ l s v₀) (h₁ : (scalarMotion d R).Small B₀.S s)
    (h₂ : (scalarMotion d R).Small B₀.T v₀)
    (hv : 7 ≤ v₀) (hs' : v₀ ≤ s)
    (hR : R ∈ D) (hq : Prime R) (hdeg : R.totalDegree ≤ b₀) (hbnd : b₀ ≤ 39)
    (hsep : pderiv 3 R ∉ D)
    (hf : (scalarMotion d R).check d b ι u n r.x ∉ Ideal.span {R}) :
    Invariant D T b ι u d j₀ n r B₀ l s v₀ R := by
  let M₀ := scalarMotion d R
  let Q := M₀.check d b ι u n r.x
  obtain ⟨hb,hx,_,_,_,ht,_⟩ := hr.bounds
  have h' : b.d ≤ r.x := by omega
  have hfee : Tariff B₀ s v₀ Q (r.wt b.d) :=
    ⟨h₁.check _ _ _ _ h' hn,h₂.check _ _ _ _ h' hn⟩
  have hw : 18768 < r.x := by omega
  have he := spec.room
  generalize hδ : (18768:ℕ) = δ₁ at hw he
  have hc := Motion.controlled h₁ h₂ hm
  have hQ : Still (M₀.differential d) D steps Q := h.still hfee
    (t:=r.x-δ₁) (by omega) he (hJ.check hm rfl b hδ hw.le hn)
    (fun z hz => Tangent.thickened (hm z hz).velocity _) hc.deriv
  refine ⟨h.weakerFresh,hJ,hR,hsep,hm,h₁,h₂,?_,hQ 0 spec.positive⟩
  have hzero : Tangent (M₀.differential d) (Ideal.span {R}) :=
    Tangent.principal (by unfold M₀;rw [scalar_fixed];exact Ideal.zero_mem _)
  have hT := hzero.inside ((Ideal.span_singleton_le_iff_mem _).mpr hR)
    (Ideal.mem_span_singleton_self R)
  by_cases hl : affineDegree D ≤ 83000
  · refine Tangent.low h.prime h.dim_eq hq hR hsep (hT 100)
      (p:=2130706433) (by decide) (by omega) ?_
    intro F hF hF'
    have hh : F.totalDegree ≤ 83000 := by exact_mod_cast hF'.trans hl
    have ht' : Tariff B₀ s v₀ F 41500 := by
      constructor
      · rw [hs.first]
        exact (WeightCap.of_total hh).mono (by omega)
      rw [hs.second]
      exact (weight_ordinary (k:=3) (fun i => by omega) _).mono (by omega)
    exact h.still ht' (t:=1) (by decide) (by omega)
      (fun z hz => thick_one.mpr (h.sites z hz _ hF)) hc.samples hc.deriv
  apply Tangent.test h.prime h.dim_eq hq hf (hT steps) hQ (p:=2130706433) spec.size
  have hd : Q.totalDegree ≤ (37236*37236+2*37236)*s := by
    have ht' := hfee.first
    rw [hs.first] at ht'
    have ha := hr.bounds.2.2.1
    have hw' : r.wt b.d ≤ 37236*37236+2*37236 :=
      (Nat.sub_le _ _).trans (Nat.add_le_add (Nat.mul_le_mul ha ha) (Nat.mul_le_mul_left _ ha))
    exact (total_of_cap ht').trans (Nat.mul_le_mul_right _ hw')
  have hq' : (R.totalDegree:ℚ)*Q.totalDegree ≤ steps*83000 := by
    exact_mod_cast (Nat.mul_le_mul hdeg hd).trans spec.tangent
  change (R.totalDegree:ℚ)*Q.totalDegree < _
  exact lt_of_le_of_lt hq' (mul_lt_mul_of_pos_left (lt_of_not_ge hl) (by exact_mod_cast spec.positive))

end Aster71
end
end

/- AsterPoleAmbient71 -/
section
/-! The shifted determinant does not vanish identically on a small
hypersurface carrying a large regular sample. -/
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

open MvPolynomial
variable {b₀ w₀ : ℕ}

theorem JetData.ambientFreshWide
    (h : JetData f ι (ν Polynomial.X) d j₀ T 3 n) (hb : PhysicalBase k d ι n)
    (hr : r.Valid b.d) (ht₀ : 1 < T.card) (ht : 13700000000000*v₀^2*R.totalDegree < T.card)
    (hq : Prime R) (hR : ShortEq k R)
    (hv : ∀ z ∈ T,eval (j₀ z) R = 0)
    (ha : ∀ z ∈ T,eval (j₀ z) (pderiv 3 R) ≠ 0)
    (hW : (scalarMotion d R).Small Fin.val v₀) (hv₀ : 0 < v₀) :
    (scalarMotion d R).check d b ι (ν Polynomial.X) n r.x ∉ Ideal.span {R} := by
  intro hc
  have hp := Ideal.isPrime_span_singleton_of_prime hq
  have hd : dim (Ideal.span {R}) = 3 := by
    have hh := natDegree_affineHilbertPolynomial_span_singleton_add_one hq.ne_zero hp.ne_top
    rw [Nat.card_eq_fintype_card,Fintype.card_fin] at hh
    exact Nat.succ.inj hh
  have hs (z : K) (hz : z ∈ T) : j₀ z ∈ zeroLocus E (Ideal.span {R}) := by
    intro F hF
    rw [aeval_eq_eval]
    exact (Ideal.span_singleton_le_iff_mem (RingHom.ker (eval (j₀ z)))).mpr (hv z hz) hF
  have hm (z : K) (hz : z ∈ T) : (scalarMotion d R).Regular d (j₀ z) :=
    (h.aligned z hz).full_regular (hv z hz) (ha z hz)
  have ht' : Tangent ((scalarMotion d R).differential d) (Ideal.span {R}) :=
    Tangent.principal (by rw [scalar_fixed];exact Ideal.zero_mem _)
  have hn := hb.length
  have hx := hr.bounds.2.2.1
  obtain ⟨F,inst,φ,he,⟨g⟩⟩ := h.assemble rfl hm hr (by omega) hp ht₀ hs ht'
    (by rw [scalar_rate,sub_self];exact Ideal.zero_mem _) hc
  letI := ((baseMap φ).comp (lifted E : k →+* E)).toAlgebra
  have hbase : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c := fun _ => rfl
  have hseen : ∀ z ∈ T,Sees φ (scalarMotion d R) g.deriv (j₀ z) := by
    intro z _ A _ _ e
    exact point_le fun i => e i (g.orbit.lower i)
  have hG : R ∈ RingHom.ker φ := he ▸ Ideal.mem_span_singleton_self R
  have hd' : dim (RingHom.ker φ) = 3 := he ▸ hd
  have hg := g.covered (lifted E) hbase h rfl hm hseen (by rwa [←he]) hx (by omega)
  let L := (affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
  have hl : 0 < L := leadingCoeff_affineHilbertPolynomial_pos (RingHom.ker_isPrime φ).ne_top
  obtain ⟨κ₀,hι⟩ := hb.inclusion
  have hu := g.scalar_rank (m:=2) hbase hι hb.deriv h.fresh hb.char hr (by omega) hb.upper
    hW (fun i hi => by omega) hv₀ hG hR (chart_three hG hR hq.ne_zero) hd'
    (e:=11*L/10) (by change L<11*L/10;linarith)
    (a:=7700000000*(v₀:ℚ)^2*L) (by
      push_cast
      norm_num
      linarith only [show 0 < (v₀:ℚ)^2*L by positivity])
  have hu' := hg.mass (RingHom.ker_isPrime φ) hd' (by decide)
    (fun z hz => ⟨0,regular_three (by rw [←he];exact hs z hz) hG (ha z hz)⟩) hu
    (b:=13700000000000*(v₀:ℚ)^2*L) (by
      norm_num [Nat.factorial]
      linarith only [show 0 < (v₀:ℚ)^2*L by positivity])
  rw [←he] at hu'
  have hh := cap_points (by simp) hs hu'
  have he' : (6:ℚ)*L = R.totalDegree := by
    have hh' := affineDegree_span_singleton hq.ne_zero
    rw [he,affineDegree,show (affineHilbertPolynomial (RingHom.ker φ)).natDegree = 3 from hd'] at hh'
    simpa [Nat.factorial,L] using hh'
  norm_num [Nat.factorial] at hh
  have hh' : (T.card:ℚ) ≤ 13700000000000*(v₀:ℚ)^2*R.totalDegree := by
    rw [←he']
    convert hh using 1 <;> ring
  exact (not_lt_of_ge hh') (by exact_mod_cast ht)

theorem JetData.ambientFresh
    (h : JetData f ι (ν Polynomial.X) d j₀ T 3 n) (hb : PhysicalBase k d ι n)
    (hr : r.Valid b.d) (ht : 60000000000000000 ≤ T.card ∧ (v₀ ≤ 7 ∨ 90000000000000000 ≤ T.card))
    (hq : Prime R) (hdeg : R.totalDegree ≤ 28) (hR : ShortEq k R)
    (hv : ∀ z ∈ T,eval (j₀ z) R = 0)
    (ha : ∀ z ∈ T,eval (j₀ z) (pderiv 3 R) ≠ 0)
    (hW : (scalarMotion d R).Small Fin.val v₀) (hv₀ : 0 < v₀)
    (hmax : v₀ ≤ 15 ∨ v₀ ≤ 17 ∧ R.totalDegree ≤ 21 ∨ v₀ ≤ 19 ∧ R.totalDegree ≤ 15) :
    (scalarMotion d R).check d b ι (ν Polynomial.X) n r.x ∉ Ideal.span {R} := by
  refine h.ambientFreshWide hb hr (by have := ht.1;omega) ?_ hq hR hv ha hW hv₀
  rcases ht with ⟨ht,hv₇|ht'⟩
  · rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left hv₇ 2) hdeg)).trans_lt
      (lt_of_lt_of_le (by decide : 13700000000000*(7^2*28) < 60000000000000000) ht)
  have hbnd : v₀^2*R.totalDegree ≤ 6300 := by
    rcases hmax with hmax|⟨hv,hb⟩|⟨hv,hb⟩
    · exact (Nat.mul_le_mul (Nat.pow_le_pow_left hmax 2) hdeg).trans (by decide)
    · exact (Nat.mul_le_mul (Nat.pow_le_pow_left hv 2) hb).trans (by decide)
    · exact (Nat.mul_le_mul (Nat.pow_le_pow_left hv 2) hb).trans (by decide)
  rw [Nat.mul_assoc]
  exact (Nat.mul_le_mul_left _ hbnd).trans_lt
    (lt_of_lt_of_le (by decide : 13700000000000*6300 < 90000000000000000) ht')

end Aster71
end
end

/- AsterPoleSurface71 -/
section
/-! Regular samples on a sufficiently populated hypersurface enjoy the
smaller square rate without a second physical equation. -/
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

open MvPolynomial
variable {b₀ w₀ : ℕ}

theorem JetData.pole_surfaceFresh [CharP E 2130706433]
    (h : JetData f ι (ν Polynomial.X) d j₀ T 3 n) (hb : PhysicalBase k d ι n)
    (hr : r.Valid b.d) (ht₀ : 1 < T.card) (ht : 13700000000000*v₀^2*b₀ < T.card)
    (hq : Prime R) (hR : ShortEq k R)
    (hv : ∀ z ∈ T,eval (j₀ z) R = 0)
    (ha : ∀ z ∈ T,eval (j₀ z) (pderiv 3 R) ≠ 0)
    (hs : Speeds B₀ l s v₀) (hl : l ≤ 49584) (h3 : 3 ∣ l)
    (hdeg : Law R 3 b₀ w₀) (hi : 3 ∈ R.vars) (hmax : b₀ ≤ 39)
    (hb₀ : 2*(b₀-1) ≤ s) (hw₀ : 2*(w₀-3)+1 ≤ v₀)
    (hv₀ : 7 ≤ v₀) (hs' : v₀ ≤ s) (hmax' : s ≤ 76) :
    RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _ => 1) 2 ((freshRate b₀ s:ℚ)^2/(l:ℚ)^2) := by
  obtain ⟨κ₀,hι⟩ := hb.inclusion
  have ht' := (Nat.mul_le_mul_left (13700000000000*v₀^2) hdeg.ordinary).trans_lt ht
  have hf := h.ambientFreshWide hb hr ht₀ ht' hq hR hv ha (hdeg.second (d:=d) hw₀) hs.index
  have h₁ : (scalarMotion d R).Small B₀.S s :=
    by rw [hs.first];exact hdeg.first hs.ordinary hb₀
  have h₂ : (scalarMotion d R).Small B₀.T v₀ :=
    by rw [hs.second];exact hdeg.second hw₀
  have hn := hb.length
  have hc := hr.bounds.2.2.2.1
  have hx := hr.bounds.2.2.1
  have ht' := hr.bounds.2.2.2.2.2.2.2.2.2.1
  have hcurve := h.curve hdeg hi (p:=2130706433) (by omega) hs hb₀ hw₀ hr (by omega) (by omega)
  obtain ⟨extra,steps,spec⟩ := reserve_fresh_wide hr hmax hmax'
  refine RateCap.mono ?_ spec.money
  intro D hD hp hd
  rw [←load_incident]
  let U := incident D T j₀
  have hu : U ⊆ T := incident_sub
  have hsites (z : K) (hz : z ∈ U) : j₀ z ∈ zeroLocus E D := (mem_incident.mp hz).2
  have hreg (z : K) (hz : z ∈ U) : (scalarMotion d R).Regular d (j₀ z) :=
    (h.aligned z (hu hz)).full_regular (hv z (hu hz)) (ha z (hu hz))
  by_contra hh
  have hH : Heavy B₀ D U j₀ s v₀ l ((r.c+1:ℚ)/l) (r.surface+extra) :=
    ⟨hp,hd,hsites,hs.pos,hs.horizontal,hs.vertical,by positivity,
      (hcurve.restrict hD).sub hu,hh⟩
  have hD' := hD (Ideal.mem_span_singleton_self R)
  have hsep : pderiv 3 R ∉ D := by
    intro h'
    have he : U.card = 0 := card_eq_zero.mpr (eq_empty_of_forall_notMem
      (fun z hz => ha z (hu hz) (by rw [←aeval_eq_eval];exact hsites z hz _ h')))
    exact hh (load_unit hd (by rw [he,Nat.cast_zero];positivity))
  have hI := hH.poleFresh spec hr (by omega) (h.sub hu (le_refl 3)) hreg hs h₁ h₂ hv₀ hs'
    hD' hq hdeg.ordinary hmax hsep hf
  exact hI.closed hι hb.deriv hb.char hr (by omega) hb.upper hs.index hl h3 hs.second
    (fun i => by rw [hs.first,mul_one];exact (Nat.mul_le_mul_left _ hs').trans hs.horizontal)
    hs.vertical hR (chart_two hD' hR hq hf hI.singular (Or.inr rfl))

end Aster71
end
end

/- AsterBandRate71 -/
section
/-! The three scalar surface bounds with a common
scale. All are used with the same curve estimate. -/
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

namespace Band
variable (h : Band B₀ R b₀ u₀ s v₀ l)
include h

theorem poleFresh (hr : r.Valid b.d)
    (hp : PhysicalBase k d ι n)
    (hj : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (ht₀ : 1 < T.card) (ht : 13700000000000*v₀^2*b₀ < T.card) (hR : ShortEq k R)
    (hv : ∀ z ∈ T,eval (j₀ z) R = 0)
    (ha : ∀ z ∈ T,eval (j₀ z) (pderiv 3 R) ≠ 0)
    (hb : b₀ ≤ 39) (hv₀ : 7 ≤ v₀) (hs : v₀ ≤ s) (hs' : s ≤ 76) :
    RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _ => 1) 2 ((freshRate b₀ s:ℚ)^2/(l:ℚ)^2) := by
  exact hj.pole_surfaceFresh hp hr ht₀ ht h.prime hR hv ha h.speed
    h.scale h.multiple h.law h.active hb h.deg h.indexSpeed hv₀ hs hs'

end Band
end Census
end Aster71
end
end
end UnitArc117

section UnitMidBound
set_option autoImplicit false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
local notation "Coord" => Fin 4

/-- The graph estimate needed only in the range of indices 52 through 64. -/
structure MidBound : Prop where
  reduced {E k : Type} [Field E] [Field k] [Infinite E] [CharP E 2130706433]
    [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
    {d : Derivation ℤ E E} {n l s v₀ b₀ w₀ w₁ : ℕ}
    {f : Family} {b : f.Basis} {ι : K →+* E} {κ₀ : K →+* k}
    {r : Rate} {U : MvPolynomial Coord E} {T : Finset K}
    {j₀ : K → Coord → E} {B₀ : Box Coord}
    (hjet : JetData f ι (algebraMap (Polynomial k) E Polynomial.X) d j₀ T 3 n)
    (he : Speeds B₀ l s v₀) (hι : ι = (lifted E).comp κ₀) (hd' : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hmax : r.surface ≤ 75084) (hl : l ≤ 35000) (h3 : 3 ∣ l) (ha : l*v₀ ≤ B₀.a)
    (hs : 109 ≤ s) (hv : 109 ≤ v₀) (hs' : s ≤ 492)
    (hu : Law U 3 b₀ w₀) (hb : 2*(b₀-1) ≤ s) (hw : 2*(w₀-3)+1 ≤ v₀) (hws : 33*v₀ ≤ 20*s+19)
    (hi : 3 ∈ U.vars) (hb' : b₀ ≤ 247) (hw' : w₀ ≤ 64) (hq : Prime U)
    (hU : PolyBox k w₁ U) (hu' : w₁ ≤ 1100000000)
    (haux : ∃ V, V ∉ Ideal.span {U} ∧ V.totalDegree ≤ 7619 ∧ WeightCap Fin.val 3284 V ∧
      ShortEq k V ∧ ∀ z ∈ T, eval (j₀ z) V = 0) :
    RateCap (B₀.chart E) (Ideal.span {U}) T j₀ (fun _ => 1) 2 (4550000000/(l:ℚ)^2)

end Aster71
end
end UnitMidBound

section UnitMidProved
set_option autoImplicit false
noncomputable section
namespace Aster71
open Koala73.Geometry

theorem MidBound.proved : MidBound := by
  constructor
  intro E k _ _ _ _ _ _ d n l s v₀ b₀ w₀ w₁ f b ι κ₀ r U T j₀ B₀
    hj he hι hd hc hr hn hn' hmax hl h3 ha hs hv hs' hu hb hw hws hi hb' hw' hq hU hu' haux
  have hG := hj.midgraph_reduced he hι hd hc hr hn hn' hmax hl h3 ha hs hv hs'
    hu hb hw hws hi hb' hw' hq (MidPole.midgraph_cut he hs hv hr hmax (by omega)) hU hu' haux
  intro P hP hp hdim
  exact cap_mono (hG P hP hp hdim) (fun _ => le_rfl) (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by norm_num) (by positivity)) (coeff_nonneg hdim.le))

end Aster71
end
end UnitMidProved
