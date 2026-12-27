import ProximityPrize.SubmissionLower.FourthTrace
set_option linter.all false

set_option Elab.async false
-- SweepReduced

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

variable {b₀ w₀ w₁ : ℕ}

open Contact.JointSeed.Fourth

variable {X₀ Y₀ : MvPolynomial Coord E} {c : ℚ} {w₂ : ℕ}

theorem Heavy.pick_fast [CharP E 2130706433]
    (hh : Heavy B₀ G T j₀ s v₀ l c 49000) (he : Speeds B₀ l s v₀)
    (hj : JetData f ι u d j₀ T 3 n)
    (hs : 364 ≤ s) (hv : 153 ≤ v₀) (hd : NaturalDeriv k d)
    (hu : Law U 3 b₀ w₀) (hi : 3 ∈ U.vars) (hb' : b₀ ≤ 229) (hw' : w₀ ≤ 98)
    (hU : PolyBox k w₁ U) (hu' : w₁ ≤ 1100000000) (hUg : U ∈ G)
    (hh₁ : Bounds X₀ Y₀) (hy : Y₀ ≠ 0) (hy' : PolyBox k w₂ Y₀) (hy'' : w₂ ≤ 1100000000)
    (hrel : ∀ z ∈ T, 24 * eval (j₀ z) X₀ = eval (j₀ z) Y₀ * d (j₀ z 3)) :
    ∃ (M : Motion E Coord), ∃ R L b₁ a, Law R 3 b₁ a ∧ b₁ ≤ 229 ∧ a ≤ 98 ∧
      R ∈ G ∧ pderiv 3 R ∉ G ∧ ShortEq k R ∧
      M.value = 0 ∧ Normal d M ∧ M.Small B₀.S s ∧ M.Small B₀.T v₀ ∧
      L ∉ G ∧ Tariff B₀ s v₀ L 2 ∧
      ∀ z ∈ T, eval (j₀ z) L ≠ 0 → eval (j₀ z) (pderiv 3 R) ≠ 0 ∧ M.Regular d (j₀ z) := by
  by_cases hY : Y₀ ∈ G
  · have hm := has_variable hh.prime.ne_top hY hy
    let i := Y₀.vars.max' hm
    have hi' : i ∈ Y₀.vars := max'_mem _ _
    have hlaw : Law Y₀ i 182 76 :=
      ⟨total_of_cap hh₁.lead,hh₁.endCap,fun _ ha => le_max' _ _ ha⟩
    obtain ⟨F,k',t,hF,_,h₁,h₂,h₃,h₄⟩ :=
      hlaw.trace hi' (Derived.base (d:=d) (H:=Y₀)) (by decide : 182 < 2130706433) hh.prime.ne_top hY
    obtain ⟨R,a,hf,hf',hder,hmem,hunk⟩ := hh.prolonged he hj.aligned (by decide) hF h₂ h₃ h₄
    refine ⟨scalarMotion d R,R,pderiv 3 R,182,a,hf,by decide,by omega,hmem,hunk,
      hder.wide_short hd hy' hy'' (hlaw.ordinary.trans (by decide)),rfl,Aster71.scalar_rate d R,
      ?_,?_,hunk,⟨?_,?_⟩,?_⟩
    · rw [he.first];exact hf.first he.ordinary (by omega)
    · rw [he.second];exact hf.second (by omega)
    · rw [he.first];exact ((WeightCap.of_total hf.ordinary).pd 3).mono (by omega)
    · rw [he.second];exact (hf.index.pd 3).mono (by omega)
    exact fun z hz hx => ⟨hx,(hj.aligned z hz).full_regular
      (by rw [←aeval_eq_eval];exact hh.sites z hz _ hmem) hx⟩
  obtain ⟨R,a,hf,hf',hder,hmem,hunk⟩ :=
    hh.full he hj.aligned (by omega) hu hi (by omega : b₀<2130706433) hUg
  refine ⟨engine d X₀ Y₀,R,Y₀ * pderiv 3 R,b₀,a,hf,hb',by omega,hmem,hunk,
    hder.wide_short hd hU hu' (hu.ordinary.trans hb'),rfl,engine_rate d X₀ Y₀,
    ?_,?_,hh.prime.mul_notMem hY hunk,⟨?_,?_⟩,?_⟩
  · rw [he.first];exact hh₁.one d hs
  · rw [he.second];exact hh₁.idx d hv
  · rw [he.first];exact (hh₁.lead.mul ((WeightCap.of_total hf.ordinary).pd 3)).mono (by omega)
  · rw [he.second];exact (hh₁.endCap.mul (hf.index.pd 3)).mono (by omega)
  intro z hz hx
  rw [map_mul] at hx
  exact ⟨right_ne_zero_of_mul hx,regular (hj.aligned z hz) (left_ne_zero_of_mul hx) (hrel z hz)⟩

def Trace.fastFee (v : ℕ) := Trace.cash v false + 2 * 117300

theorem Trace.fastCost (v : ℕ) {l : ℕ} (hc : r.c+1 ≤ 117300) :
    ((Trace.cash v false)/(l:ℚ)^2) + ((r.c+1:ℚ)/l)*(((2:ℕ):ℚ)/l) ≤ (Trace.fastFee v)/(l:ℚ)^2 := by
  have hh : (r.c:ℚ)+1 ≤ 117300 := by exact_mod_cast hc
  unfold Trace.fastFee
  rw [pow_two,div_mul_div_comm,←add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  push_cast
  linarith

theorem JetData.fast_reduced [CharP E 2130706433]
    (hjet : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (he : Speeds B₀ l s v₀) (hι : ι = (lifted E).comp κ₀) (hd' : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hmax : r.surface ≤ 74950) (hl : l ≤ 49584) (h3 : 3 ∣ l) (ha : l*v₀ ≤ B₀.a)
    (hs : v₀ ≤ s) (hv : 153 ≤ v₀) (hsm : 364 ≤ s) (hs' : s ≤ 456)
    (hu : Law U 3 b₀ w₀)
    (hi : 3 ∈ U.vars) (hb' : b₀ ≤ 229) (hw' : w₀ ≤ 98) (hq : Prime U)
    (hU : PolyBox k w₁ U) (hu' : w₁ ≤ 1100000000)
    (hh₁ : Bounds X₀ Y₀) (hy : Y₀ ≠ 0) (hy' : PolyBox k w₂ Y₀) (hy'' : w₂ ≤ 1100000000)
    (hrel : ∀ z ∈ T, 24 * eval (j₀ z) X₀ = eval (j₀ z) Y₀ * d (j₀ z 3))
    (haux : ∃ V, V ∉ Ideal.span {U} ∧ V.totalDegree ≤ 7652 ∧ WeightCap Fin.val 3284 V ∧
      ShortEq k V ∧ ∀ z ∈ T, eval (j₀ z) V = 0) :
    RateCap (B₀.chart E) (Ideal.span {U}) T j₀ (fun _ => 1) 2 ((Trace.fastFee v₀)/(l:ℚ)^2) := by
  obtain ⟨V,hV,hVd,hVw,hVk,hVz⟩ := haux
  have hc' := hr.bounds.2.2.2.1
  have hc : r.c+1 ≤ 117300 := by have := hr.tight;omega
  have hβ := hr.bounds.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hcost,_,_⟩ := Trace.wide_costs v₀ false (l:=l) hc hmax hr.charges.2.2.1.le
  intro P hP hprime hdim
  let W₀ := incident P T j₀
  let C₀ := (r.c+1:ℚ)/l
  let A₀ := C₀*(49000/l)
  let M₀ := coeff (B₀.chart E) P 2
  have hm : 0 ≤ M₀ := coeff_nonneg hdim.le
  have hC : 0 ≤ C₀ := by unfold C₀;positivity
  have hW : W₀ ⊆ T := incident_sub
  have hz (z : K) (hw : z ∈ W₀) : j₀ z ∈ zeroLocus E P := (mem_incident.mp hw).2
  have hj := hjet.sub hW (le_refl 3)
  have hcur := hh₁.curves (I₀:=P) hj he hsm hv hy
    (fun z hz => hrel z (hW hz)) hr (by omega) (by omega)
  have hbase := hP (Ideal.mem_span_singleton_self U)
  rw [←load_incident]
  have hdir : (Trace.cash v₀ false)/(l:ℚ)^2 ≤ (Trace.fastFee v₀)/(l:ℚ)^2 :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right _ _)) (by positivity)
  by_cases hh : Cap (load P W₀ j₀ (fun _ => 1)) 2 (A₀*M₀)
  · exact cap_mono hh (fun _ => le_rfl) (mul_le_mul_of_nonneg_right (hcost.trans hdir) hm)
  have hh₀ : Heavy B₀ P W₀ j₀ s v₀ l C₀ 49000 :=
    ⟨hprime,hdim,hz,he.pos,he.horizontal,he.vertical,hC,hcur,by simpa [A₀,M₀] using hh⟩
  obtain ⟨M,R,L,b₁,a,hf,hb₁,ha₁,hmem,hunk,hRk,h₀,hM,h₁,h₂,hL,hcostL,hreg⟩ :=
    hh₀.pick_fast he hj hsm hv hd' hu hi hb' hw' hU hu' hbase hh₁ hy hy' hy''
      (fun z hz => hrel z (hW hz))
  let S₀ := W₀.filter (fun z => eval (j₀ z) L ≠ 0)
  have hS : S₀ ⊆ W₀ := filter_subset _ _
  refine cap_mono ?_ (fun _ => le_rfl) (mul_le_mul_of_nonneg_right (Trace.fastCost v₀ hc) hm)
  refine hcur.discard (d:=2) hC (by decide) le_rfl hprime hdim hL
    (hcostL.allowed he.pos he.horizontal he.vertical) ?_
  by_cases hex : Cap (load P S₀ j₀ (fun _ => 1)) 2 (A₀*M₀)
  · exact cap_mono hex (fun _ => le_rfl) (mul_le_mul_of_nonneg_right hcost hm)
  have hheavy : Heavy B₀ P S₀ j₀ s v₀ l C₀ 49000 :=
    ⟨hprime,hdim,fun z hz' => hz z (hS hz'),he.pos,he.horizontal,he.vertical,hC,hcur.sub hS,
      by simpa [A₀,M₀] using hex⟩
  exact Trace.fast_trim (hj.sub hS (le_refl 3)) he hι hd' hchar hr hn hn' hmax hl h3 ha hs hv hsm hs'
    hheavy hq hbase hi hu hb' hw' hV hVd hVw (fun z hz => hVz _ (hW (hS hz))) hmem hunk
    (fun z hz => (hreg z (hS hz) (mem_filter.mp hz).2).1) hf hb₁ ha₁ h₀ hM h₁ h₂
    (fun z hz => (hreg z (hS hz) (mem_filter.mp hz).2).2)
    hRk (hU.wide_short hu' (hu.ordinary.trans hb')) hVk

end Aster71
end

