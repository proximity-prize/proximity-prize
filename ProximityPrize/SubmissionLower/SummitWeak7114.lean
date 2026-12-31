import ProximityPrize.SubmissionLower.Tarn7101
import ProximityPrize.SubmissionLower.Sky022
import ProximityPrize.SubmissionLower.Sky031
import ProximityPrize.SubmissionLower.Sky040
import ProximityPrize.SubmissionLower.SummitBoost7114

set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

section WeakGraph
set_option maxHeartbeats 4800000
set_option maxRecDepth 42000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Weak
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry
open Iris71.Geo.Flow Iris71.Geo.Ruling Iris71.Dual
open MvPolynomial (degreeOf pderiv degreeOf_add_le pderiv_eq_zero_of_notMem_vars mem_vars_iff_degreeOf_ne_zero)
open scoped Classical
variable {P P' : Ideal R} {F F' B : R} {H H' : Raw} {d : ℕ} {axis : Bool}

private theorem graph_le (v : Graph P H) (v' : Graph P' H')
    (hb : Prime B) (hd : degreeOf 2 B = 0) (h : B ∈ P) (h' : B ∈ P') : P ≤ P' := by
  have h₁ : B ∣ includeRaw H :=
    ((hb.irreducible.dvd_iff.mp ((v.test B hd).mp h)).resolve_left
      (fun ht => v.prime.ne_top (Ideal.eq_top_of_isUnit_mem _ v.main ht))).dvd
  have h₂ : B ∣ includeRaw H' :=
    ((hb.irreducible.dvd_iff.mp ((v'.test B hd).mp h')).resolve_left
      (fun ht => v'.prime.ne_top (Ideal.eq_top_of_isUnit_mem _ v'.main ht))).dvd
  have hm : includeRaw H ∈ P' := P'.mem_of_dvd h₁ h'
  have hl : includeRaw (Flow.move H) ∈ P' := by
    have ht := v'.tangent (f:=H) hm
    rw [Motor.turn,pderiv_eq_zero_of_notMem_vars (fun h => mem_vars_iff_degreeOf_ne_zero.mp h v.free),mul_zero,sub_zero] at ht
    change includeRaw (Flow.slope H' * move H) ∈ P' at ht
    rw [map_mul] at ht
    exact (v'.prime.mem_or_mem ht).resolve_left v'.live
  have hd' : degreeOf 2 (includeRaw (Flow.slope H)) = 0 := by
    rw [raw_var,Flow.slope,two_mul]
    have hz : degreeOf 2 (pderiv 1 H) ≤ 0 := (deriv_degree _ _ _).trans v.free.le
    exact Nat.eq_zero_of_le_zero ((degreeOf_add_le ..).trans (max_le hz hz))
  have hn : includeRaw (Flow.slope H) ∉ P' :=
    fun hs => v.live (P.mem_of_dvd (h₂.trans ((v'.test _ hd').mp hs)) h)
  intro f hf
  obtain ⟨n,a,b,hf'⟩ := v.eliminate hf
  have hs : f * includeRaw (Flow.slope H) ^ n ∈ P' := by
    rw [← map_pow,hf']
    exact P'.add_mem (P'.mul_mem_left _ hl) (P'.mul_mem_left _ hm)
  exact (v'.prime.mem_or_mem hs).resolve_right fun hs' => hn (v'.prime.mem_of_pow_mem n hs')

theorem graph_unique (v : Graph P H) (v' : Graph P' H')
    (hb : Prime B) (hd : degreeOf 2 B = 0) (h : B ∈ P) (h' : B ∈ P') : P = P' :=
  le_antisymm (graph_le v v' hb hd h h') (graph_le v' v hb hd h' h)

theorem graph_G (hp : Parent P axis) (q : PlaneLaw P F d) (v : InGraph P F H)
    (hy : planeY F = 1) (hx : planeX F ≤ 5) : degreeG P ≤ 297/100 := by
  have h₁ := q.invariant_price hp.prime hp.size hp.seeds
    ((v.lift.fits q.free).polar q.xy hy.ge) v.graph.law v.graph.live
  have hd := q.degree_one hp.prime hp.size ((v.lift.fits q.free).polar q.xy hy.ge) v.graph.law v.graph.live
  have hx' : (planeX F:ℚ) ≤ 5 := by exact_mod_cast hx
  rw [q.exactG hp.size]
  norm_num [Plane.curveFee,Plane.fee,Plane.area,θ,hy,hd] at h₁ ⊢
  linarith only [h₁,hx']

end Iris71.Geo.Weak
end
end WeakGraph

section WeakSite
set_option maxHeartbeats 4000000
set_option maxRecDepth 36000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Weak
open Iris71.Geo.Flow Iris71.Geo.Ruling Atlas71 Atlas71.Multi Finset Koala73.Geometry
open MvPolynomial (degreeOf)
open scoped Classical
variable {τ ι ν : Type} [Fintype τ] [Fintype ι] [Fintype ν]
variable {l : Lens τ ι ν} {Q : MotionB} {P : Ideal R}
variable {pool : Finset (Ideal R)} {w : Ideal R → ℚ} {ax : Ideal R → Bool}

/-- A plane in the small price band must have a graph certificate. -/
def Site (l : Lens τ ι ν) (Q : MotionB) (P : Ideal R) : Prop :=
  ∃ f d, PlaneLaw P f d ∧ (Q.gain*Q.Y ≤ l.magnitude f ∨
    ∃ H, InGraph P f H ∧ dim (planeIdeal P) = 3 ∧ planeX f = 5 ∧ planeY f = 1)

theorem Site.of_screen (h : ∃ f d, PlaneLaw P f d ∧ Q.gain*Q.Y ≤ l.magnitude f) :
    Site l Q P := by
  obtain ⟨f,d,p,h⟩ := h
  exact ⟨f,d,p,.inl h⟩

theorem Site.of_graph {f : R} {d : ℕ} {H : Raw} (p : PlaneLaw P f d) (v : InGraph P f H)
    (hv : dim (planeIdeal P) = 3) (hx : planeX f = 5) (hy : planeY f = 1) :
    Site l Q P := ⟨f,d,p,.inr ⟨H,v,hv,hx,hy⟩⟩

theorem rebates (ht : Q.gain*Q.Y ≤ l.coeff * topRate)
    (hs : ∀ P ∈ pool, w P ≠ 0 →
      Parent P (ax P) ∧ w P = l.bill Q.E (ax P) P ∧ Site l Q P)
    (hb : ∀ {P : Ideal R} {a : Bool} {f : R} {d : ℕ} {H : Raw}, Parent P a →
      dim (planeIdeal P) = 3 → PlaneLaw P f d → InGraph P f H →
      planeX f = 5 → planeY f = 1 → l.magnitude f < Q.gain*Q.Y →
      l.bill Q.E a P ≤ 2*Q.E*Q.V*Q.Y^2) :
    l.RebatesB Q pool id w := by
  intro F prime _ _ _ hsmall _ I hI mem
  have hl := (div_lt_iff₀ Q.degree).mp hsmall
  have hfree : degreeOf 2 F = 0 := by
    by_contra hn
    have h₁ : (1:ℚ) ≤ degreeOf 2 F := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have h₂ : topRate ≤ intrinsic F := (le_mul_of_one_le_right
      (show 0 ≤ topRate by norm_num [topRate]) h₁).trans (high_factor F)
    exact hl.not_ge (ht.trans ((mul_le_mul_of_nonneg_left h₂ l.positive.le).trans (l.rel F)))
  have one (P : Ideal R) (hP : P ∈ I) :
      F ∈ P ∧ (∃ H, Graph P H) ∧ w P ≤ 2*Q.E*Q.V*Q.Y^2 := by
    obtain ⟨hm,hw⟩ := mem P hP
    obtain ⟨hp,he,f,d,p,hr⟩ := hs P (hI hP) hw
    have hlow := lt_of_le_of_lt (l.dvd ((p.test F hfree).mp hm) prime.ne_zero) hl
    obtain ⟨H,v,hv,hx,hy⟩ := hr.resolve_left hlow.not_ge
    exact ⟨hm,⟨H,v.graph⟩,he.le.trans (hb hp hv p v hx hy hlow)⟩
  rcases I.eq_empty_or_nonempty with he|⟨P,hP⟩
  · rw [he,sum_empty]
    have he := zero_lt_one.trans Q.heavy
    have hv := Q.volume
    positivity
  obtain ⟨hm,⟨H,hg⟩,hu⟩ := one P hP
  rw [sum_eq_single_of_mem P hP]
  · exact hu
  intro P' hp' hne
  obtain ⟨h',⟨H',hg'⟩,_⟩ := one P' hp'
  exact (hne (graph_unique hg' hg prime hfree h' hm)).elim

private theorem multiplier_le (Q : MotionB) (a : Bool) : multiplier a Q.E ≤ Q.E := by
  cases a
  · exact Q.heavy.le
  exact le_rfl

theorem rebates_g (ht : Q.gain*Q.Y ≤ topRate)
    (hy : Q.Y = weakTop) (hv : Q.V = Dual.V)
    (hs : ∀ P ∈ pool, w P ≠ 0 →
      Parent P (ax P) ∧ w P = baseProjection.bill Q.E (ax P) P ∧ Site baseProjection Q P) :
    baseProjection.RebatesB Q pool id w := by
  apply rebates (ax:=ax) (by change _ ≤ 1*topRate; rwa [one_mul]) hs
  intro P a f d H hp _ q v hx hy' _
  change multiplier a Q.E*degreeG P ≤ _
  have he := zero_lt_one.trans Q.heavy
  refine (mul_le_mul (multiplier_le Q a) (graph_G hp q v hy' hx.le) (degreeG_nn hp) he.le).trans ?_
  rw [hy,hv]
  exact (mul_le_mul_of_nonneg_left
    (show (297/100:ℚ) ≤ 2*Dual.V*weakTop^2 by norm_num [Dual.V,weakTop]) he.le).trans_eq (by ring)

def ZSite (l : Lens τ ι ν) (Q : MotionB) (P : Ideal R) : Prop :=
  ∃ f d, PlaneLaw P f d ∧ (Q.gain*Q.Y ≤ l.magnitude f ∨
    ∃ H, InGraph P f H ∧ dim (planeIdeal P) = 3 ∧ planeX f ≤ 5 ∧ planeY f = 1)

theorem ZSite.of_screen (h : ∃ f d, PlaneLaw P f d ∧ Q.gain*Q.Y ≤ l.magnitude f) :
    ZSite l Q P := by
  obtain ⟨f,d,p,h⟩ := h
  exact ⟨f,d,p,.inl h⟩

theorem ZSite.of_graph {f : R} {d : ℕ} {H : Raw} (p : PlaneLaw P f d) (v : InGraph P f H)
    (hv : dim (planeIdeal P) = 3) (hx : planeX f ≤ 5) (hy : planeY f = 1) :
    ZSite l Q P := ⟨f,d,p,.inr ⟨H,v,hv,hx,hy⟩⟩

theorem rebatesZ (ht : Q.gain*Q.Y ≤ l.coeff * topRate)
    (hs : ∀ P ∈ pool, w P ≠ 0 →
      Parent P (ax P) ∧ w P = l.bill Q.E (ax P) P ∧ ZSite l Q P)
    (hb : ∀ {P : Ideal R} {a : Bool} {f : R} {d : ℕ} {H : Raw}, Parent P a →
      dim (planeIdeal P) = 3 → PlaneLaw P f d → InGraph P f H →
      planeX f ≤ 5 → planeY f = 1 → l.magnitude f < Q.gain*Q.Y →
      l.bill Q.E a P ≤ 2*Q.E*Q.V*Q.Y^2) :
    l.RebatesB Q pool id w := by
  intro F prime _ _ _ hsmall _ I hI mem
  have hl := (div_lt_iff₀ Q.degree).mp hsmall
  have hfree : degreeOf 2 F = 0 := by
    by_contra hn
    have h₁ : (1:ℚ) ≤ degreeOf 2 F := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have h₂ : topRate ≤ intrinsic F := (le_mul_of_one_le_right
      (show 0 ≤ topRate by norm_num [topRate]) h₁).trans (high_factor F)
    exact hl.not_ge (ht.trans ((mul_le_mul_of_nonneg_left h₂ l.positive.le).trans (l.rel F)))
  have one (P : Ideal R) (hP : P ∈ I) :
      F ∈ P ∧ (∃ H, Graph P H) ∧ w P ≤ 2*Q.E*Q.V*Q.Y^2 := by
    obtain ⟨hm,hw⟩ := mem P hP
    obtain ⟨hp,he,f,d,p,hr⟩ := hs P (hI hP) hw
    have hlow := lt_of_le_of_lt (l.dvd ((p.test F hfree).mp hm) prime.ne_zero) hl
    obtain ⟨H,v,hv,hx,hy⟩ := hr.resolve_left hlow.not_ge
    exact ⟨hm,⟨H,v.graph⟩,he.le.trans (hb hp hv p v hx hy hlow)⟩
  rcases I.eq_empty_or_nonempty with he|⟨P,hP⟩
  · rw [he,sum_empty]
    have he := zero_lt_one.trans Q.heavy
    have hv := Q.volume
    positivity
  obtain ⟨hm,⟨H,hg⟩,hu⟩ := one P hP
  rw [sum_eq_single_of_mem P hP]
  · exact hu
  intro P' hp' hne
  obtain ⟨h',⟨H',hg'⟩,_⟩ := one P' hp'
  exact (hne (graph_unique hg' hg prime hfree h' hm)).elim

theorem rebates_z (ht : Q.gain*Q.Y ≤ topRate)
    (hy : Q.Y = 34265/10000) (hv : Q.V = Dual.V)
    (hs : ∀ P ∈ pool, w P ≠ 0 →
      Parent P (ax P) ∧ w P = baseProjection.bill Q.E (ax P) P ∧ ZSite baseProjection Q P) :
    baseProjection.RebatesB Q pool id w := by
  apply rebatesZ (ax:=ax) (by change _ ≤ 1*topRate; rwa [one_mul]) hs
  intro P a f d H hp _ q v hx hy' _
  change multiplier a Q.E*degreeG P ≤ _
  have he := zero_lt_one.trans Q.heavy
  refine (mul_le_mul (multiplier_le Q a) (graph_G hp q v hy' hx) (degreeG_nn hp) he.le).trans ?_
  rw [hy,hv]
  exact (mul_le_mul_of_nonneg_left
    (show (297/100:ℚ) ≤ 2*Dual.V*(34265/10000)^2 by norm_num [Dual.V]) he.le).trans_eq (by ring)

theorem ZSite.from_graph {f : R} {d : ℕ} {H : Raw} (p : PlaneLaw P f d) (v : InGraph P f H)
    (hv : dim (planeIdeal P) = 3) (hy : 1 ≤ planeY f) (ht : Q.gain*Q.Y ≤ weakTop) :
    ZSite baseProjection Q P := by
  by_cases hh : weakTop ≤ intrinsic f
  · exact ZSite.of_screen ⟨f,d,p,ht.trans hh⟩
  have h := lt_of_not_ge hh
  rw [p.intrinsic_eq,weakTop,Dual.V] at h
  have h₁ : (1 : ℚ) ≤ planeY f := by exact_mod_cast hy
  have h₂ : (planeY f:ℚ) ≤ planeX f := by exact_mod_cast p.xy
  have h₃ : planeY f = 1 := by
    by_contra hn
    have ha : (2 : ℚ) ≤ planeY f := by exact_mod_cast (show 2 ≤ planeY f by omega)
    linarith only [h,h₂,ha]
  have hx : planeX f ≤ 5 := by
    by_contra! hn
    have ha : (6 : ℚ) ≤ planeX f := by exact_mod_cast (show 6 ≤ planeX f by omega)
    linarith only [h,h₁,ha]
  exact ZSite.of_graph p v hv hx h₃

end Iris71.Geo.Weak
end
end WeakSite
