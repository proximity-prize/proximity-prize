import ProximityPrize.SubmissionLower.Arc014
set_option linter.all false
set_option Elab.async false

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E : Type} [Field E] {b s v l k n r t : ℕ}
  {G : MvPolynomial Coord E} {P I : Ideal (MvPolynomial Coord E)}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
  {B : Box Coord} {j : K → Coord → E} {T : Finset K}

structure Trace (B : Box Coord) (P : Ideal (MvPolynomial Coord E))
    (T : Finset K) (j : K → Coord → E) (l s v r : ℕ) : Prop where
  prime : P.IsPrime
  dim_eq : dim P = 1
  speeds : Speeds B l s v
  inj : Set.InjOn j (T : Set K)
  sites : ∀ z ∈ T, j z ∈ zeroLocus E P
  excess : ¬ Cap (load P T j (fun _ => 1)) 1 ((r:ℚ)/l * coeff (B.chart E) P 1)

theorem Trace.contains (h : Trace B P T j l s v r)
    (hg : Tariff B s v G k) (ht : 0 < t) (hk : k ≤ t*r)
    (hv : ∀ z ∈ T, G ∈ thick (j z) t) : G ∈ P := by
  by_contra hne
  apply h.excess
  have ha := hg.allowed h.speeds.pos h.speeds.horizontal h.speeds.vertical
  have hc := curve_cut (v:=fun _ => t*1) h.inj h.prime h.dim_eq hne ha
    (fun z hz => Ideal.mem_sup_right (by simpa using hv z hz))
  rw [load_scale (w:=fun _ => 1)] at hc
  refine cap_cancel hc ht ?_
  rw [←mul_assoc,←mul_div_assoc,←Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr hk) (by positivity)) (coeff_nonneg h.dim_eq.le)

theorem Trace.still (h : Trace B P T j l s v r)
    (hg : Tariff B s v G k) (ht : 0 < t) (hk : k+n ≤ t*r)
    (hv : ∀ z ∈ T, G ∈ thick (j z) t) (hd : ∀ z ∈ T, Tangent D (thick (j z) t))
    (step : ∀ {a f}, Tariff B s v f a → Tariff B s v (D f) (a+1)) :
    Still D P n G := by
  intro i hi
  have hu : Tariff B s v (D^[i] G) (k+i) := by
    clear hi
    induction i with
    | zero => exact hg
    | succ i ih => rw [Function.iterate_succ_apply'];exact step ih
  exact h.contains hu ht (by omega) (fun z hz => (hd z hz).still (hv z hz) n i hi)

theorem Trace.impose (h : Trace B P T j l s v r) (hc : Controlled B D T j s v)
    (hg : G ∈ P) (he : G.totalDegree ≤ k*s) (hv : 3*G.totalDegree ≤ k*v)
    (hn : k+n ≤ r) : Still D P n G := by
  have ha : Tariff B s v G k := by
    constructor
    · rw [h.speeds.first]
      exact WeightCap.of_total he
    rw [h.speeds.second]
    apply (weight_ordinary (k:=3) (by intro i;omega) G).mono
    rwa [mul_comm]
  exact h.still ha (t:=1) (by decide) (by simpa using hn)
    (fun z hz => thick_one.mpr (h.sites z hz G hg)) hc.samples hc.deriv

theorem trace_tangent [CharP E 2130706433]
    (hi : I.IsPrime) (hd : dim I = 2) (hip : I ≤ P)
    (hp : P.IsPrime) (he : dim P = 1) (ht : Tangent D I)
    (hg : G ∉ I) (hs : Still D P n G) (hn : n < 2130706433)
    (hc : (G.totalDegree:ℚ)*affineDegree I < n*affineDegree P) : Tangent D P := by
  have ha : I ⊔ Ideal.span {G} ≤ Still.ideal D P n :=
    sup_le (fun _ h => ht.inside hip h n) ((Ideal.span_singleton_le_iff_mem _).mpr hs)
  have hu : dim (I ⊔ Ideal.span {G}) ≤ 1 := (cut_drop hi hg).trans_eq (by rw [hd])
  apply Tangent.of_budget (B:=ordinary E Coord) hp hn hu ha
  refine (coeff_principal hi hd hg (show (ordinary E Coord).lifts G G.totalDegree
    from ⟨G,le_rfl,rfl⟩)).trans_lt ?_
  rw [ordinary_coeff hd,ordinary_coeff he] at hc
  norm_num [Nat.factorial] at hc ⊢
  linarith only [hc]

end Aster71
end
