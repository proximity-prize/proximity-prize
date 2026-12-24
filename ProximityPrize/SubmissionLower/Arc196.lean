import ProximityPrize.SubmissionLower.Arc182
import ProximityPrize.SubmissionLower.Arc120
import ProximityPrize.SubmissionLower.Arc121
import ProximityPrize.SubmissionLower.Arc122
import ProximityPrize.SubmissionLower.Arc123
import ProximityPrize.SubmissionLower.Arc124
import ProximityPrize.SubmissionLower.Arc125
import ProximityPrize.SubmissionLower.Arc126
import ProximityPrize.SubmissionLower.Arc127
import ProximityPrize.SubmissionLower.Arc128
import ProximityPrize.SubmissionLower.Arc129
import ProximityPrize.SubmissionLower.Arc130
import ProximityPrize.SubmissionLower.Arc131
import ProximityPrize.SubmissionLower.Arc132
import ProximityPrize.SubmissionLower.Arc133
import ProximityPrize.SubmissionLower.Arc134
import ProximityPrize.SubmissionLower.Arc135
import ProximityPrize.SubmissionLower.Arc136
import ProximityPrize.SubmissionLower.Arc137
import ProximityPrize.SubmissionLower.Arc138
import ProximityPrize.SubmissionLower.Arc139
import ProximityPrize.SubmissionLower.Arc140
import ProximityPrize.SubmissionLower.Arc141
import ProximityPrize.SubmissionLower.Arc142
import ProximityPrize.SubmissionLower.Arc143
import ProximityPrize.SubmissionLower.Arc144
import ProximityPrize.SubmissionLower.Arc145
import ProximityPrize.SubmissionLower.Arc146
import ProximityPrize.SubmissionLower.Arc147
import ProximityPrize.SubmissionLower.Arc148
import ProximityPrize.SubmissionLower.Arc149
import ProximityPrize.SubmissionLower.Arc150
import ProximityPrize.SubmissionLower.Arc151
import ProximityPrize.SubmissionLower.Arc152
import ProximityPrize.SubmissionLower.Arc153
import ProximityPrize.SubmissionLower.Arc154
import ProximityPrize.SubmissionLower.Arc155
import ProximityPrize.SubmissionLower.Arc156
import ProximityPrize.SubmissionLower.Arc157
import ProximityPrize.SubmissionLower.Arc158
import ProximityPrize.SubmissionLower.Arc159
import ProximityPrize.SubmissionLower.Arc160
import ProximityPrize.SubmissionLower.Arc161
import ProximityPrize.SubmissionLower.Arc162
import ProximityPrize.SubmissionLower.Arc163
import ProximityPrize.SubmissionLower.Arc164
import ProximityPrize.SubmissionLower.Arc165
import ProximityPrize.SubmissionLower.Arc166
import ProximityPrize.SubmissionLower.Arc167
import ProximityPrize.SubmissionLower.Arc168
import ProximityPrize.SubmissionLower.Arc169
import ProximityPrize.SubmissionLower.Arc170
import ProximityPrize.SubmissionLower.Arc171
import ProximityPrize.SubmissionLower.Arc172
import ProximityPrize.SubmissionLower.Arc173
import ProximityPrize.SubmissionLower.Arc174
import ProximityPrize.SubmissionLower.Arc175
import ProximityPrize.SubmissionLower.Arc176
import ProximityPrize.SubmissionLower.Arc184
import ProximityPrize.SubmissionLower.Arc185
import ProximityPrize.SubmissionLower.Arc186
import ProximityPrize.SubmissionLower.Arc187
import ProximityPrize.SubmissionLower.Arc188
import ProximityPrize.SubmissionLower.Arc189
import ProximityPrize.SubmissionLower.Arc190
import ProximityPrize.SubmissionLower.Arc191
import ProximityPrize.SubmissionLower.Arc192
import ProximityPrize.SubmissionLower.Arc193
import ProximityPrize.SubmissionLower.Arc194
import ProximityPrize.SubmissionLower.Arc195
set_option Elab.async true
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option Elab.async true
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
namespace Aster71.Swell
open Tests
theorem convert_plan {b u : ℕ} (p : Plan b u) : Bank.Plan b u := by
  obtain ⟨a,w,l,d,c,hp,h⟩ := p
  exact ⟨a,w,l,d,c,hp,fun j L hj => h j L (hj.trans (Bank.level_le ..))⟩

theorem bank_plans {b u : ℕ} (h : core b u) : Bank.Plan b u := by
  unfold core narrow at h
  have hl : 5 ≤ u := by omega
  have hu : u ≤ 9 := by omega
  interval_cases u
  · have hb : 10 ≤ b := by omega
    have hc : b ≤ 18 := by omega
    interval_cases b
    · exact Bank.sailPlan5_10
    · exact Bank.sailPlan5_11
    · exact Bank.sailPlan5_12
    · exact Bank.sailPlan5_13
    · exact convert_plan sailPlan5_14
    · exact convert_plan sailPlan5_15
    · exact convert_plan sailPlan5_16
    · exact convert_plan sailPlan5_17
    · exact convert_plan sailPlan5_18
  · have hb : 2 ≤ b := by omega
    have hc : b ≤ 20 := by omega
    interval_cases b
    · exact convert_plan sailPlan6_2
    · exact convert_plan sailPlan6_3
    · exact convert_plan sailPlan6_4
    · exact convert_plan sailPlan6_5
    · exact convert_plan sailPlan6_6
    · exact Bank.sailPlan6_7
    · exact Bank.sailPlan6_8
    · exact Bank.sailPlan6_9
    · exact Bank.sailPlan6_10
    · exact Bank.sailPlan6_11
    · exact Bank.sailPlan6_12
    · exact Bank.sailPlan6_13
    · exact Bank.sailPlan6_14
    · exact convert_plan sailPlan6_15
    · exact convert_plan sailPlan6_16
    · exact convert_plan sailPlan6_17
    · exact convert_plan sailPlan6_18
    · exact convert_plan sailPlan6_19
    · exact convert_plan sailPlan6_20
  · have hb : 3 ≤ b := by omega
    have hc : b ≤ 21 := by omega
    interval_cases b
    · exact convert_plan sailPlan7_3
    · exact convert_plan sailPlan7_4
    · exact convert_plan sailPlan7_5
    · exact convert_plan sailPlan7_6
    · exact convert_plan sailPlan7_7
    · exact convert_plan sailPlan7_8
    · exact convert_plan sailPlan7_9
    · exact convert_plan sailPlan7_10
    · exact convert_plan sailPlan7_11
    · exact convert_plan sailPlan7_12
    · exact convert_plan sailPlan7_13
    · exact convert_plan sailPlan7_14
    · exact convert_plan sailPlan7_15
    · exact convert_plan sailPlan7_16
    · exact convert_plan sailPlan7_17
    · exact convert_plan sailPlan7_18
    · exact convert_plan sailPlan7_19
    · exact convert_plan sailPlan7_20
    · exact convert_plan sailPlan7_21
  · have hb : 3 ≤ b := by omega
    have hc : b ≤ 21 := by omega
    interval_cases b
    · exact convert_plan sailPlan8_3
    · exact convert_plan sailPlan8_4
    · exact convert_plan sailPlan8_5
    · exact convert_plan sailPlan8_6
    · exact convert_plan sailPlan8_7
    · exact convert_plan sailPlan8_8
    · exact convert_plan sailPlan8_9
    · exact convert_plan sailPlan8_10
    · exact convert_plan sailPlan8_11
    · exact convert_plan sailPlan8_12
    · exact convert_plan sailPlan8_13
    · exact convert_plan sailPlan8_14
    · exact convert_plan sailPlan8_15
    · exact convert_plan sailPlan8_16
    · exact convert_plan sailPlan8_17
    · exact convert_plan sailPlan8_18
    · exact convert_plan sailPlan8_19
    · exact convert_plan sailPlan8_20
    · exact convert_plan sailPlan8_21
  · have hb : 16 ≤ b := by omega
    have hc : b ≤ 18 := by omega
    interval_cases b
    · exact convert_plan sailPlan9_16
    · exact convert_plan sailPlan9_17
    · exact convert_plan sailPlan9_18

theorem bank_min (b u : ℕ) : 570 ≤ Bank.level b u := by
  rw [Bank.level,le_min_iff]
  refine ⟨by decide,?_⟩
  split_ifs <;> decide
end Aster71.Swell
/- AsterCoastClosure71 -/
section
/-! Fund the simultaneous interpolant and eliminate all possible tails. -/
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

theorem Trace.halt (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 9) (cut : D.natDegree ≤ Bank.level H.totalDegree (Raw.index H)) : False := by
  let d := 131071+D.natDegree
  have hd : d≤132011 := (Nat.add_le_add_left τ.short 131071)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178460 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
  obtain ⟨a,w,l,d₀,c,p,hfund⟩ := bank_plans hh.band
  obtain ⟨m,e,δ,he,hallow,hF⟩ := hfund D.natDegree (altitude d H)
    cut (altitude_degree d hh.prime.ne_zero) hL
  have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
  obtain ⟨r,hr,hs⟩ := p.supply _ (full_width hh hu) hq
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Banner.interpolate hh.toAtom τ.positive
    (π:=S.swap l) (fun P hv => S.stable P hv) hμ IRSProfile.card_index hφ hF hr
  obtain ⟨table⟩ := g.table
  exact reject hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
    ρ h₀ hroof p (hs n hn) τ.short he
    (fun z hz i j h₁ h₂ => τ.further hh hu hμ hφ hallow hy hz h₁ h₂)

end Aster71.Swell
end
end

/- AsterCoastChord71 -/
section
/-! Pass a chord to a split divisor of degree exactly equal to the gap. -/
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

open Koala73.Slices Koala73.Slices.Orbit

variable {B V : Polynomial K} {F : Decoders} {w₀ : K}

theorem exact_trace [IsAlgClosed k] (ρ : K →+* k)
    (h : Chord fam.r fam.g fam.labels B V F a w₀)
    (lo : a+1≤B.natDegree) (hi : B.natDegree≤a+940) :
    ∃ D : Polynomial k,D.natDegree=B.natDegree-a ∧ Trace ρ fam D (axis ρ F V w₀) := by
  have ht : B.natDegree-a ≤ (B.map ρ).natDegree := by
    rw [Polynomial.natDegree_map]
    exact Nat.sub_le ..
  obtain ⟨D,hD,he⟩ := split_factor ht
  refine ⟨D,he,by omega,by omega,?_,?_,?_,?_⟩
  · intro z hz
    exact (h.degree z hz).trans (by omega)
  · intro i
    apply IsCoprime.of_isCoprime_of_dvd_left _ hD
    apply IsCoprime.symm
    refine (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr ?_
    intro hx
    have hv : (B.map ρ).eval (grid ρ i)=0 := Polynomial.dvd_iff_isRoot.mp hx
    rw [grid,Polynomial.eval_map_apply] at hv
    exact (h.sites i) (ρ.injective (hv.trans (map_zero ρ).symm))
  · have ha := (Polynomial.isCoprime_map ρ).mpr (h.clean w₀ h.anchor)
    rw [h.affine w₀,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C] at ha
    exact IsCoprime.of_isCoprime_of_dvd_left
      (((Polynomial.isCoprime_map ρ).mpr h.slope).mul_right ha) hD
  · intro z hz
    have ht := (Polynomial.map_dvd_map' ρ).mpr (h.residue z hz)
    rw [h.affine z,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,map_sub ρ,
      Polynomial.map_mul,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C] at ht
    unfold Axis.residue Axis.factorAt axis
    dsimp only
    apply hD.trans
    convert dvd_neg.mpr ht using 1
    rw [map_sub]
    ring

end Aster71.Swell
end
end

