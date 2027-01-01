import ProximityPrize.SubmissionLower.MoveQuad18
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.FluxSix18
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Swell Disc18 High18 Koala73.Pivot7101
open scoped Classical Pointwise
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Infinite E] [CharP k 2130706433] [CharP E 2130706433]
  {ρ : K →+* k} {fam : Family} {H : Form k} {ν : Shape} {μ : I → ℕ}
  {b j q n Δ ζ h : ℕ}
open DiscMark18 DiscDone18 MarkMove18 Deck
local notation "toE" => MvPolynomial.map (σ:=Fin 4) (algebraMap (Polynomial k) E)
theorem top_split (hu : Raw.index H=6)
    (hν : ν 0=0) (hw : ord ν=6) (hf : fiber H ν ≠ 0) (hmin : minOrder H ν.degree) :
    (ν.degree=2 → (toE H).degreeOf 3=2) ∧ (3≤ν.degree → (toE H).degreeOf 3≤1) := by
  have heq : (toE H).degreeOf 3=H.degreeOf 3 := by
    rw [degreeOf,degreeOf,degrees_map_of_injective _ (IsFractionRing.injective ..)]
  rw [heq]
  have hv (x : Shape) (hx : x∈H.support) : ord x≤6 := (Finset.le_sup (f:=ord) hx).trans hu.le
  constructor
  · intro ht
    have h₀ : ν 3=2 := by rw [deg_eq] at ht; rw [ord_eq] at hw; omega
    have hn := Polynomial.leadingCoeff_ne_zero.mpr hf
    rw [←Polynomial.coeff_natDegree,fiber_coeff] at hn
    apply le_antisymm
    · exact degreeOf_le_iff.mpr fun x hx => by have ho := hv x hx;rw [ord_eq] at ho;omega
    by_contra! he
    have hl := degreeOf_le_iff.mp (show H.degreeOf 3≤1 by omega) _ (mem_support_iff.mpr hn)
    simp [Finsupp.single_apply,h₀] at hl
  intro hn
  refine degreeOf_le_iff.mpr fun x hx => ?_
  have ho := hv x hx
  by_contra! he
  have htop : ord x = 6 := by rw [ord_eq] at ho ⊢;omega
  have hs := hmin x hx htop
  simp only [Harvest.size,Harvest.pos] at hs
  rw [ord_eq] at ho
  omega
open Banner
private theorem quad_light_fit {b L L₀ s U : ℕ}
    (hx : L₀+h*b≤L+1074*b) (hs : 178295*s≤262144*(46150-Δ)+262144*L₀) :
    (thin_rule Δ).Holds b L h 0 s U := by
  simp only [Rule.Holds,thin_rule]
  constructor <;> omega
private theorem quad_tag_fit {b L s U : ℕ}
    (hx : s≤262144*(b+6)) (hg : 262144*(n+ζ)≤178295*U) :
    (tag_rule b ζ).Holds b L h n s U := by
  simp only [Rule.Holds,tag_rule]
  constructor <;> omega
theorem settle_split (hl : Reach18.High b 6 (unit18*q) j)
    (h₂ : QuadDone b (unit18*q) (132024*b) j 2 6)
    (hb₁ : 8≤b) (hb₂ : b≤39)
    (h : ∀ n,3≤n → n≤6 → Split b j Δ ζ n)
    (h₀ : Scope 0 b 6 (unit18*q) 0 (132024*b) j 0 0 (thin_rule Δ))
    (h₁ : Scope 0 b 6 (unit18*q) 1 (132024*b) j 132145 (178295-ζ) (tag_rule b ζ)) :
    Bound18 b 6 q := by
  intro k E _ _ _ _ _ _ _ _ ρ fam F H g pkt r hb hu
  subst b
  obtain ⟨_,_,_,_,_,c,hc₁,hc₂⟩ := pkt.chord
  obtain ⟨D,T,τ⟩ := nau9 ρ c hc₁ hc₂
  obtain ⟨Φ,hΦ,hEΦ,φ,hφ,hf⟩ := field (E:=E) r.full.prime
  obtain ⟨δ₀,hd⟩ := Deck.has_shift hφ hf g.d
  have hj := hl.bound
  obtain ⟨s,hs⟩ := hl.high
  have hq := hl.tall
  rw [←hu] at hs hq
  have ht := Nat.le_of_lt_succ (High18.upper r.toAtom r.full g
    (pkt.widebox r.toAtom) pkt.fits r.large hq hs)
  have hfloor := τ.floor
  have htight := τ.tight
  have hlow := altitude_degree (131071+D.natDegree) r.prime.ne_zero
  have hle := (Nat.mul_le_mul_right H.totalDegree
    (show 132024≤131071+D.natDegree by omega)).trans hlow
  have hhi := (altitude_mono (show 131071+D.natDegree≤132145 by omega) H).trans ht
  choose μ hm using fun i => precision_exists r.toAtom (grid ρ i) (word ρ fam i)
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hw' : width (MvPolynomial.map (algebraMap (Polynomial k) E) H) ≤ Raw.index H := (width_bound _).trans r.full.index.le
  obtain ⟨ν,hν,hw,hbase,hn,hn',hmin⟩ := exists_minimal r.prime.ne_zero hu
  by_cases h₂' : ν.degree=2
  · have hlocal := localLaw_of_precision (Or.inl rfl) hν hw hu hbase hm
    rw [←h₂'] at h₂
    obtain ⟨r₀,n₀,χ,hχ,hmark,hpaid⟩ := h₂ k ρ fam (fiber H ν) _ _ _ pkt.fits hfloor htight hle hhi hlow
      (fun _ hv hc => pressure (E:=E) (by decide) hbase htight hlocal hv hc)
    have hdeg := (top_split (E:=E) hu hν hw hbase hmin).1 h₂'
    rw [←hu] at hpaid
    obtain ⟨hG,hno⟩ := Aster71.Swell.Flux18.screening r.full hdeg
    rcases Padded18.run_or_guard r.full g hφ hf hd hdeg hb₂ with hrun|hs
    · exact solo_visible τ r g hφ hf hd hdeg hb₁ hb₂ (by omega) hG hno hrun hm hχ hmark hpaid.2 hj hhi
    exact plain_solo (d:=2) τ r g hφ hf hd (hdeg.le.trans (by decide)) hw' (.inr ⟨by decide,hs⟩)
      hm hχ hmark hpaid.1 hj hhi
  have hdeg := (top_split (E:=E) hu hν hw hbase hmin).2 (by omega)
  have hplans {m n : ℕ} {χ : I → ℕ} (hχ : ∀ i,χ i≤m) (hmark : Mark ρ fam χ n)
      (hp : Plain 0 H.totalDegree 6 (unit18*q) (altitude (131071+D.natDegree) H)
        D.natDegree n (∑ i,μ i) (∑ i,χ i) m) : False := by
    rw [←hu] at hp
    exact plain_solo (d:=0) τ r g hφ hf hd hdeg (hw'.trans hu.le) (.inl (Plane.single φ δ₀)) hm hχ hmark hp hj hhi
  rcases extract (E:=E) r.prime.ne_zero hu ht hm hν hw hbase (by omega) hn' hmin h with hcut|⟨P,hP,hdeg,hgain⟩
  · refine hplans (m:=0) (fun _ => le_rfl) (unmarked ρ fam)
      (h₀ _ _ _ _ _ hfloor htight hle hhi le_rfl le_rfl hlow ?_)
    exact quad_light_fit (shift_height htight H) hcut
  have hmin := height_floor hP.ne_zero 132145
  rw [hdeg,mul_one] at hmin
  have hmax := agree_total_le IRSProfile.card_index hP hdeg (grid ρ) (word ρ fam)
  have hsum : ∑ i, μ i ≤ 262144*(H.totalDegree+6) := by
    refine (sum_le_sum (s:=univ) (fun i _ => contact_bound r.toAtom (hm i).divides)).trans ?_
    rw [sum_const,card_univ,IRSProfile.card_index,smul_eq_mul,hu]
  refine hplans (agree_le hP hdeg _ _) (linear_mark hP hdeg pkt.fits ρ)
    (h₁ _ _ _ _ _ hfloor htight hle hhi hmin (by omega) hlow ?_)
  exact quad_tag_fit hsum hgain
end Aster71.Contact.FluxSix18
end
