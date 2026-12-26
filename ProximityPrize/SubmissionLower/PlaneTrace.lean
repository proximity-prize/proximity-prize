import ProximityPrize.SubmissionLower.PlaneCurve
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
    (hs : 96 ≤ s) (hv : 96 ≤ v₀) (hs' : s ≤ 420)
    (hp : G.IsPrime) (hd : dim G = 2) (htop : MvPolynomial.X 3 ∈ G)
    (ht : Tangent ((planeMotion d R).differential d) G)
    (h₁ : (planeMotion d R).Small B₀.S s) (h₂ : (planeMotion d R).Small B₀.T v₀)
    (hreg : ∀ z ∈ T, (planeMotion d R).Regular d (j₀ z))
    (hR : R ∈ G) (hpR : Prime R) (hdeg : R.totalDegree ≤ 209)
    (hRk : ShortEq k R) (hact : active R 2) (hneq : ∀ z ∈ T, eval (j₀ z) (pderiv 2 R) ≠ 0)
    (hcheck : (planeMotion d R).check d b ι (ν Polynomial.X) n r.x ∉ G) :
    RateCap (B₀.chart E) G T j₀ (fun _ => 1) 1 (78750/(l:ℚ)) := by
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
  have h : Trace B₀ D U₁ j₀ l s v₀ 78750 :=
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
  refine h.plane_closed hj (hle htop) (hle hR) hrd hreg' h₂ hc' hc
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
