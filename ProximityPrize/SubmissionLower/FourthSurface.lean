import ProximityPrize.SubmissionLower.FourthCompare
import ProximityPrize.SubmissionLower.FourthStable
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.JointSeed.Fourth
open MvPolynomial Finset Module Koala73.Geometry
open scoped Classical Pointwise
open ProximityPrize.Benchmark Koala73.Protocol
local notation "Coord" => Fin 4
variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {F G : MvPolynomial Coord E} {x : Coord → E} {w : Coord → ℕ}
  {T : Finset K} {f : Family} {ι : K →+* E} {u : E}
  {j : K → Coord → E} {B : Box Coord}
  {a b c s v l m n : ℕ}

def dir (F G : MvPolynomial Coord E) (i : Coord) :=
  if i = 3 then 24 * F else G * after 3 i

def engine (d : Derivation ℤ E E) (F G : MvPolynomial Coord E) : Motion E Coord where
  D := G * G
  R := dr d G (dir F G) G + dr d G (dir F G) G
  v := fun i => G * dir F G i
  value := 0

theorem small (d : Derivation ℤ E E) (hG : WeightCap w a G)
    (hF : WeightCap w (w 3 + b) F) (hab : a ≤ b) (h : a+b ≤ c) (hc : w 0 ≤ c)
    (hw : ∀ i, WeightCap w (w i + (b-a)) (after 3 i : MvPolynomial Coord E)) :
    (engine d F G).Small w c := by
  have hd (i) : WeightCap w (w i + b) (dir F G i) := by
    unfold dir
    split
    · subst i
      simpa only [zero_add,map_ofNat] using ((WeightCap.const (w:=w) (24:E)).mul hF)
    exact (hG.mul (hw i)).mono (by omega)
  have he := dr_cap d G (dir F G) (hG.mono hab) hd hG
  exact ⟨(hG.mul hG).mono (by omega),(he.add he).mono h,
    fun i => (hG.mul (hd i)).mono (by omega),hc⟩

theorem regular (h : Aligned d x 3) (hn : eval x G ≠ 0)
    (he : 24 * eval x F = eval x G * d (x 3)) : (engine d F G).Regular d x := by
  have hv (i : Coord) : eval x (dir F G i) = eval x G * d (x i) := by
    unfold dir
    split
    · subst i
      rw [eval_mul,map_ofNat,he]
    rename_i hi
    have hh := h.trimmed i hi
    rw [freeze_full] at hh
    rw [eval_mul,hh]
  refine ⟨?_,?_,?_⟩
  · exact show eval x (G*G) ≠ 0 by rw [map_mul];exact mul_ne_zero hn hn
  · simp only [engine,eval_add,dr_eval d _ _ x hv,eval_mul,Derivation.leibniz,smul_eq_mul]
  intro i
  simp only [engine,eval_mul,hv,mul_assoc]

structure Bounds (F G : MvPolynomial Coord E) : Prop where
  first : WeightCap (fun _ => 1) 201 F
  next : WeightCap Fin.val 88 F
  lead : WeightCap (fun _ => 1) 200 G
  endCap : WeightCap Fin.val 84 G

theorem Bounds.one (h : Bounds F G) (d : Derivation ℤ E E) (hb : 400 ≤ s) :
    (engine d F G).Small (fun _ => 1) s :=
  small d (a:=200) (b:=200) h.lead h.first le_rfl hb (by omega) (after_one 3)

theorem Bounds.idx (h : Bounds F G) (d : Derivation ℤ E E) (hb : 169 ≤ v) :
    (engine d F G).Small Fin.val v :=
  small d (a:=84) (b:=85) h.endCap (h.next.mono (by decide)) (by decide) hb
    ((show (0:Coord).val ≤ 169 by decide).trans hb) (after_index 3)

theorem Bounds.stream (h : Bounds F G) (hj : JetData f ι u d j T 3 n)
    (hc : Speeds B l s v) (hs : 400 ≤ s) (hv : 169 ≤ v)
    (hn : ∀ z ∈ T, eval (j z) G ≠ 0)
    (he : ∀ z ∈ T, 24 * eval (j z) F = eval (j z) G * d (j z 3)) :
    OnCurve f ι u j T B l n (engine d F G).D ((engine d F G).flow d) :=
  (engine d F G).onCurve (d:=d) (fun z hz => regular (hj.aligned z hz) (hn z hz) (he z hz))
    hj.init hj.constant hj.unit hj.char hj.fresh hj.inside hj.inj hc.pos
    (by rw [hc.first];exact h.one d hs) (by rw [hc.second];exact h.idx d hv)
    hc.horizontal hc.vertical

variable {basis : f.Basis} {r : Rate} {I₀ P : Ideal (MvPolynomial Coord E)}
theorem Bounds.allowed (h : Bounds F G) (hc : Speeds B l s v) (hs : 400 ≤ s)
    (hv : 169 ≤ v) : Allowed (B.chart E) G (1/(l:ℚ)) := by
  have hl := hc.pos
  refine ⟨l,1,hl,B.power (a:=s) (b:=v) ?_ ?_ hc.horizontal hc.vertical,?_⟩
  · rw [hc.first,one_mul]
    exact h.lead.mono (by omega)
  · rw [hc.second,one_mul]
    exact h.endCap.mono (by omega)
  rw [Nat.cast_one,mul_one_div,div_self (by positivity)]

theorem Bounds.curves [CharP E 2130706433] (h : Bounds F G)
    (hj : JetData f ι u d j T 3 n) (hc : Speeds B l s v)
    (hs : 400 ≤ s) (hv : 169 ≤ v) (hg : G ≠ 0)
    (he : ∀ z ∈ T, 24 * eval (j z) F = eval (j z) G * d (j z 3))
    (hr : r.Valid basis.d) (hn : 2*r.beta ≤ n) (hl : l ≤ r.c) :
    RateCap (B.chart E) I₀ T j (fun _ => 1) 1 ((r.c+1:ℚ)/l) := by
  intro P _ hp hd
  by_cases hG : G ∈ P
  · have hh := has_variable hp.ne_top hG hg
    let i := G.vars.max' hh
    have hi : i ∈ G.vars := max'_mem _ _
    have hlaw : Law G i 200 84 :=
      ⟨total_of_cap h.lead,h.endCap,fun _ ha => le_max' _ _ ha⟩
    exact (hj.sub (Subset.refl _) (by omega : i ≤ 3)).curve hlaw hi (by decide : 200 < 2130706433)
      hc (by omega) (by omega) hr hn hl P (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hG)) hp hd
  rw [←load_incident,add_div]
  let S := incident P T j
  have hi : S ⊆ T := incident_sub
  have hz : ∀ z ∈ S, j z ∈ zeroLocus E P := fun _ h => (mem_incident.mp h).2
  apply discard_one (hj.inj.mono hi) hp hd hG (h.allowed hc hs hv)
  let W := S.filter fun z => eval (j z) G ≠ 0
  have hw : W ⊆ S := filter_subset _ _
  have sub := hj.sub (hw.trans hi) (le_refl 3)
  have hc' := h.stream sub hc hs hv (fun z hz => (mem_filter.mp hz).2)
    (fun z hz => he z (hi (hw hz)))
  refine hc'.onPrime hr hn hl ?_ hp hd (fun z hz' => hz z (hw hz'))
  simpa only [Motion.flow,eval_X,engine] using sub.values


def driver (F G : MvPolynomial Coord E) : Pole.Driver E :=
  ⟨G,fun _ => -(24*F)⟩

theorem driver_mover (d : Derivation ℤ E E) (F G : MvPolynomial Coord E) :
    Pole.mover d (driver F G) = engine d F G := by
  have he : Pole.field d (driver F G) = dir F G := by
    funext i
    by_cases hi : i = 3
    · subst i
      simp [Pole.field,driver,Pole.sep,Pole.num,dir,after]
    simp [Pole.field,driver,Pole.sep,dir,hi]
  simp only [Pole.mover,Pole.vel,he,engine]
  rfl

theorem Bounds.data (h : Bounds F G) (hs : 400 ≤ s) (hv : 169 ≤ v) :
    Pole.Data (driver F G) (s/2) ((v+1)/2) := by
  refine ⟨by omega,by omega,⟨h.lead.mono (by omega),h.endCap.mono (by omega)⟩,fun d => ?_⟩
  change WeightCap _ _ (-(24*F)) ∧ WeightCap _ _ (-(24*F))
  rw [← neg_mul]
  have he : -(24:MvPolynomial Coord E) = C (-(24:E)) := by simp [map_ofNat]
  rw [he]
  exact ⟨(h.first.scal _).mono (by omega),(h.next.scal _).mono (by omega)⟩
end Aster71.Contact.JointSeed.Fourth

namespace Aster71.Pole
open MvPolynomial Koala73.Geometry

theorem mover_normal {E : Type} [Field E] (d : Derivation ℤ E E) (R : Driver E) :
    Normal d (mover d R) := by
  change deriv d R (sep R * sep R) = (sep R * sep R) * (vel d R (sep R) + vel d R (sep R))
  rw [scaled,Derivation.leibniz]
  simp only [smul_eq_mul]
  ring
end Aster71.Pole
end

set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E} {δ : Derivation ℤ F F}
  {φ : MvPolynomial Coord E →+* F} {M N : Motion E Coord}
  {T : Finset K} {f : Family} {ι : K →+* E} {u : E}
  {j : K → Coord → E} {B : Box Coord}
  {s v l n y : ℕ} {a : ℚ} {P Q : Ideal (MvPolynomial Coord E)}

theorem Heavy.graph_parallel (h : Heavy B P T j s v l a 34000) (hs : Speeds B l s v)
    (hu : s ≤ 510) (hM : M.Small B.S s) (hN : N.Small B.S 510)
    (hm : ∀ z ∈ T, M.Regular d (j z)) (hn : ∀ z ∈ T, N.Regular d (j z)) :
    Parallel d P M N := by
  rw [hs.first] at hM hN
  have hh (i : Coord) : N.D * M.v i - M.D * N.v i ∈ P := by
    refine h.contains (hs.ordinary_charge _) (t:=1) (by decide) ?_ ?_
    · have h₀ := total_of_cap (hN.denom.mul (hM.velocity i))
      have h₁ := total_of_cap (hM.denom.mul (hN.velocity i))
      have h₂ := (totalDegree_sub ..).trans (max_le_max h₀ h₁)
      omega
    intro z hz
    rw [thick_one,aeval_eq_eval,map_sub,map_mul,map_mul,(hm z hz).velocity,(hn z hz).velocity,
      mul_left_comm,sub_self]
  intro A
  unfold Motion.differential
  rw [dr_apply,dr_apply,mul_add,mul_add,mul_sum,mul_sum,mul_left_comm N.D M.D,
    add_sub_add_left_eq_sub,← sum_sub_distrib]
  apply Ideal.sum_mem
  intro i _
  rw [← mul_assoc,← mul_assoc,← sub_mul]
  exact Ideal.mul_mem_right _ _ (hh i)

end Aster71
end

set_option maxHeartbeats 1500000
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

theorem Trace.graph_trim [CharP E 2130706433]
    (hjet : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (he : Speeds B₀ l s v₀) (hι : ι = (lifted E).comp κ₀) (hd' : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hmax : r.surface ≤ 75164) (hl : l ≤ 34000) (h3 : 3 ∣ l) (ha : l*v₀ ≤ B₀.a)
    (hs : 400 ≤ s) (hv : 169 ≤ v₀) (hs' : s ≤ 400)
    (graph : GraphCut B₀ j₀ l s v₀ d b ι (ν Polynomial.X) n r)
    (hh : Heavy B₀ G T j₀ s v₀ l ((r.c+1:ℚ)/l) 34000)
    (hU : Prime U) (hU' : U ∈ G) (hi : 3 ∈ U.vars)
    (hu : Law U 3 b₀ w₀) (hb' : b₀ ≤ 256) (hw : w₀ ≤ 111)
    {A₀ : Pole.Driver E} (hdata : Pole.Data A₀ (s/2) ((v₀+1)/2))
    (h₁ : (Pole.mover d A₀).Small B₀.S s) (h₂ : (Pole.mover d A₀).Small B₀.T v₀)
    (hm : ∀ z ∈ T, (Pole.mover d A₀).Regular d (j₀ z))
    (hV : V ∉ Ideal.span {U}) (hVd : V.totalDegree ≤ 7652) (hVw : WeightCap Fin.val 3284 V)
    (hVz : ∀ z ∈ T, eval (j₀ z) V = 0)
    (hR : R ∈ G) (hR' : pderiv 3 R ∉ G) (hreg : ∀ z ∈ T, eval (j₀ z) (pderiv 3 R) ≠ 0)
    {b₁ : ℕ} (hLaw : Law R 3 b₁ w₁) (hb₁ : b₁ ≤ 256) (ha₁ : w₁ ≤ 111)
    (hRk : ShortEq k R) (hUk : ShortEq k U) (hVk : ShortEq k V) :
    Cap (load G T j₀ (fun _ => 1)) 2 ((4075000000/(l:ℚ)^2)*coeff (B₀.chart E) G 2) := by
  have hc : r.c+1 ≤ 117540 := by have := hr.tight; omega
  let M := Pole.mover d A₀
  have hM : Normal d M := Pole.mover_normal d A₀
  have h₀ : M.value = 0 := rfl
  have hD (z : K) (hz : z ∈ T) : eval (j₀ z) (Pole.sep A₀) ≠ 0 := by
    intro he'
    apply (hm z hz).unit
    change eval _ (Pole.sep A₀ * Pole.sep A₀) = 0
    rw [map_mul,he',zero_mul]
  have hs₁ : (scalarMotion d R).Small B₀.S 510 := by
    rw [he.first];exact hLaw.first (by decide) (by omega)
  have hs₂ : (scalarMotion d R).Small B₀.T 217 := by
    rw [he.second];exact hLaw.second (by omega)
  have hreg' (z : K) (hz : z ∈ T) : (scalarMotion d R).Regular d (j₀ z) :=
    (hjet.aligned z hz).full_regular (by rw [←aeval_eq_eval];exact hh.sites z hz R hR) (hreg z hz)
  have hmem : V ∈ G := hh.contains (he.ordinary_charge V)
    (t:=1) (by decide) (by omega)
    (fun z hz => thick_one.mpr (by rw [aeval_eq_eval];exact hVz z hz))
  have hdeg := hu.ordinary.trans hb'
  have ht := hh.graph_implies_tangent he (p:=2130706433) (by decide) (by decide)
    hLaw h₁ h₂ hm hR hR' hb₁ hU' hU hdeg ⟨V,hV,hVd,hVz⟩
  have hpar := hh.graph_parallel he (by omega) h₁ hs₁ hm hreg'
  have ht₀ : T.Nonempty := by
    by_contra! h
    apply hh.excess
    apply load_unit hh.dim_eq
    rw [h,card_empty,Nat.cast_zero]
    positivity
  obtain ⟨y,hy⟩ := ht₀
  have hmG : M.D ∉ G := fun h' => (hm y hy).unit (by rw [←aeval_eq_eval]; exact hh.sites y hy _ h')
  have hsG : (scalarMotion d R).D ∉ G := fun h' => (hreg' y hy).unit
    (by rw [←aeval_eq_eval]; exact hh.sites y hy _ h')
  have hst := hpar.tangent hh.prime (le_refl _) hmG ht
  have hsepD : Pole.sep A₀ ∉ G := fun he' => hD y hy (by rw [←aeval_eq_eval];exact hh.sites y hy _ he')
  have hcheck : (scalarMotion d R).check d b ι (ν Polynomial.X) n r.x ∉ G := by
    intro h'
    have hstable : GraphStable G T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R :=
      ⟨hh,hjet,hR,hR',hreg',hs₂,hst,h'⟩
    exact hstable.closed hι hd' hchar hr hn hn' (by omega) hl h3 he.second
      (by intro i;rwa [he.first,mul_one]) he.vertical hRk
      (chart_two hU' hUk hU hV hmem (Or.inl hVk))
  obtain ⟨hb₂,hx,_⟩ := hr.bounds
  have hnc : M.check d b ι (ν Polynomial.X) n r.x ∉ G := fun h' =>
    hcheck ((hpar.check hh.prime (le_refl _) hmG hsG ht hM (Aster71.scalar_rate d R)
      (show M.value = (scalarMotion d R).value from h₀)
      hjet.char b ι (ν Polynomial.X) (y:=r.x) (by omega) (by omega)).mp h')
  obtain ⟨L,hL,hcost,haux,hsep⟩ := Shadow.graph_separate hh.prime hh.dim_eq hR hR' hst he (by omega) hs' (by omega)
    hU hi hu hs hb' hw hv hV hVd hVw hU' hmem
  have hgd : affineDegree G ≤ 1958912 := by
    refine (joint_degree hh.dim_eq hU hU' hV hmem).trans ?_
    exact_mod_cast (Nat.mul_le_mul hdeg hVd).trans (by decide : 256*7652 ≤ 1958912)
  have hpd := active_partial (hdeg.trans_lt (by decide : 256 < 2130706433)) hi
  let Y₀ := T.filter (fun z => eval (j₀ z) L ≠ 0)
  have hy : Y₀ ⊆ T := filter_subset _ _
  have hj := hjet.sub hy (le_refl 3)
  have hreg₁ := fun z hz => hreg' z (hy hz)
  refine cap_mono ?_ (fun _ => le_rfl)
    (mul_le_mul_of_nonneg_right (graph_costs (l:=l) hc).2.1 (coeff_nonneg hh.dim_eq.le))
  refine hh.curves.discard (d:=2) hh.pos (by decide) le_rfl hh.prime hh.dim_eq hL
    (hcost.allowed he.pos he.horizontal he.vertical) ?_
  by_contra hex
  obtain ⟨P,hle,htrace,hstill⟩ := graph A₀ G Y₀ hdata hh.prime hh.dim_eq hsepD
    (fun z hz => hh.sites z (hy hz)) (fun z hz => hD z (hy hz)) (fun z hz => hm z (hy hz)) hj hnc hex
  exact Trace.graph_absurd hj he hι hd' hchar hr hn hn' hmax hl h3 ha (by omega) (by omega) hs' hh.prime hh.dim_eq hgd
    h₀ ht h₁ h₂ (fun z hz => hm z (hy hz)) hM hpar hs₂ hreg₁ hU hU' hpd (by omega) hR hR' hV hmem hRk hUk hVk
    (L:=L) (fun z hz => (mem_filter.mp hz).2) haux hsep hcheck hle htrace hnc hstill

end Aster71
end

set_option linter.all false
set_option Elab.async false
-- SweepReduced

set_option maxHeartbeats 1900000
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
    (hh : Heavy B₀ G T j₀ s v₀ l c 34000) (he : Speeds B₀ l s v₀)
    (hj : JetData f ι u d j₀ T 3 n)
    (hs : 400 ≤ s) (hv : 169 ≤ v₀) (hd : NaturalDeriv k d)
    (hu : Law U 3 b₀ w₀) (hi : 3 ∈ U.vars) (hb' : b₀ ≤ 256) (hw' : w₀ ≤ 111)
    (hU : PolyBox k w₁ U) (hu' : w₁ ≤ 1100000000) (hUg : U ∈ G)
    (mode : (b₀ ≤ 201 ∧ w₀ ≤ 88 ∧ 2*(w₀-3)+1 ≤ v₀) ∨ ∃ X₀ Y₀ w₂, Bounds X₀ Y₀ ∧ Y₀ ≠ 0 ∧
      PolyBox k w₂ Y₀ ∧ w₂ ≤ 1100000000 ∧
      ∀ z ∈ T, 24 * eval (j₀ z) X₀ = eval (j₀ z) Y₀ * d (j₀ z 3)) :
    ∃ (A₀ : Pole.Driver E), ∃ R L b₁ a, Law R 3 b₁ a ∧ b₁ ≤ 256 ∧ a ≤ 111 ∧
      R ∈ G ∧ pderiv 3 R ∉ G ∧ ShortEq k R ∧
      Pole.Data A₀ (s/2) ((v₀+1)/2) ∧ (Pole.mover d A₀).Small B₀.S s ∧ (Pole.mover d A₀).Small B₀.T v₀ ∧
      L ∉ G ∧ Tariff B₀ s v₀ L 2 ∧
      ∀ z ∈ T, eval (j₀ z) L ≠ 0 → eval (j₀ z) (pderiv 3 R) ≠ 0 ∧ (Pole.mover d A₀).Regular d (j₀ z) := by
  have small (R : MvPolynomial Coord E) (b₁ a : ℕ) (hf : Law R 3 b₁ a)
      (hb₁ : b₁ ≤ 201) (ha₁ : a ≤ 88 ∧ 2*(a-3)+1 ≤ v₀) (hmem : R ∈ G) (hunk : pderiv 3 R ∉ G)
      (hRk : ShortEq k R) :
      ∃ (A₀ : Pole.Driver E), ∃ R L b₁ a, Law R 3 b₁ a ∧ b₁ ≤ 256 ∧ a ≤ 111 ∧
      R ∈ G ∧ pderiv 3 R ∉ G ∧ ShortEq k R ∧
      Pole.Data A₀ (s/2) ((v₀+1)/2) ∧ (Pole.mover d A₀).Small B₀.S s ∧ (Pole.mover d A₀).Small B₀.T v₀ ∧
      L ∉ G ∧ Tariff B₀ s v₀ L 2 ∧
      ∀ z ∈ T, eval (j₀ z) L ≠ 0 → eval (j₀ z) (pderiv 3 R) ≠ 0 ∧ (Pole.mover d A₀).Regular d (j₀ z) := by
    refine ⟨Pole.implicitDriver R,R,pderiv 3 R,b₁,a,hf,by omega,by omega,hmem,hunk,hRk,
      Pole.from_law hf (by omega) (by omega) (by omega) (by omega),?_,?_,hunk,⟨?_,?_⟩,?_⟩
    · rw [he.first,Pole.implicit_mover];exact hf.first he.ordinary (by omega)
    · rw [he.second,Pole.implicit_mover];exact hf.second (by omega)
    · rw [he.first];exact ((WeightCap.of_total hf.ordinary).pd 3).mono (by omega)
    · rw [he.second];exact (hf.index.pd 3).mono (by omega)
    rw [Pole.implicit_mover]
    exact fun z hz hx => ⟨hx,(hj.aligned z hz).full_regular
      (by rw [←aeval_eq_eval];exact hh.sites z hz _ hmem) hx⟩
  rcases mode with ⟨hb,hw⟩ | ⟨X₀,Y₀,w₂,hh₁,hy,hy',hy'',hrel⟩
  · obtain ⟨R,a,hf,hf',hder,hmem,hunk⟩ :=
      hh.full he hj.aligned (by omega) hu hi (by omega : b₀<2130706433) hUg
    exact small R b₀ a hf hb (by omega) hmem hunk (hder.graph_short hd hU hu' (hu.ordinary.trans hb'))
  by_cases hY : Y₀ ∈ G
  · have hm := has_variable hh.prime.ne_top hY hy
    let i := Y₀.vars.max' hm
    have hi' : i ∈ Y₀.vars := max'_mem _ _
    have hlaw : Law Y₀ i 200 84 :=
      ⟨total_of_cap hh₁.lead,hh₁.endCap,fun _ ha => le_max' _ _ ha⟩
    obtain ⟨F,k',t,hF,_,h₁,h₂,h₃,h₄⟩ :=
      hlaw.trace hi' (Derived.base (d:=d) (H:=Y₀)) (by decide : 200 < 2130706433) hh.prime.ne_top hY
    obtain ⟨R,a,hf,hf',hder,hmem,hunk⟩ := hh.prolonged he hj.aligned (by decide) hF h₂ h₃ h₄
    exact small R 200 a hf (by decide) (by omega) hmem hunk
      (hder.graph_short hd hy' hy'' (hlaw.ordinary.trans (by decide)))
  obtain ⟨R,a,hf,hf',hder,hmem,hunk⟩ :=
    hh.full he hj.aligned (by omega) hu hi (by omega : b₀<2130706433) hUg
  refine ⟨driver X₀ Y₀,R,Y₀ * pderiv 3 R,b₀,a,hf,hb',by omega,hmem,hunk,
    hder.graph_short hd hU hu' (hu.ordinary.trans hb'),hh₁.data hs hv,
    ?_,?_,hh.prime.mul_notMem hY hunk,⟨?_,?_⟩,?_⟩
  · rw [he.first,driver_mover];exact hh₁.one d hs
  · rw [he.second,driver_mover];exact hh₁.idx d hv
  · rw [he.first];exact (hh₁.lead.mul ((WeightCap.of_total hf.ordinary).pd 3)).mono (by omega)
  · rw [he.second];exact (hh₁.endCap.mul (hf.index.pd 3)).mono (by omega)
  rw [driver_mover]
  intro z hz hx
  rw [map_mul] at hx
  exact ⟨right_ne_zero_of_mul hx,regular (hj.aligned z hz) (left_ne_zero_of_mul hx) (hrel z hz)⟩

theorem JetData.graph_reduced [CharP E 2130706433]
    (hjet : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (he : Speeds B₀ l s v₀) (hι : ι = (lifted E).comp κ₀) (hd' : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hmax : r.surface ≤ 75164) (hl : l ≤ 34000) (h3 : 3 ∣ l) (ha : l*v₀ ≤ B₀.a)
    (hs : 400 ≤ s) (hv : 169 ≤ v₀) (hs' : s ≤ 400)
    (hu : Law U 3 b₀ w₀) (mode : (b₀ ≤ 201 ∧ w₀ ≤ 88 ∧ 2*(w₀-3)+1 ≤ v₀) ∨ ∃ X₀ Y₀ w₂, Bounds X₀ Y₀ ∧ Y₀ ≠ 0 ∧
      PolyBox k w₂ Y₀ ∧ w₂ ≤ 1100000000 ∧
      ∀ z ∈ T, 24 * eval (j₀ z) X₀ = eval (j₀ z) Y₀ * d (j₀ z 3))
    (hi : 3 ∈ U.vars) (hb' : b₀ ≤ 256) (hw' : w₀ ≤ 111) (hq : Prime U)
    (hU : PolyBox k w₁ U) (hu' : w₁ ≤ 1100000000)
    (haux : ∃ V, V ∉ Ideal.span {U} ∧ V.totalDegree ≤ 7652 ∧ WeightCap Fin.val 3284 V ∧
      ShortEq k V ∧ ∀ z ∈ T, eval (j₀ z) V = 0) :
    RateCap (B₀.chart E) (Ideal.span {U}) T j₀ (fun _ => 1) 2 (4076000000/(l:ℚ)^2) := by
  obtain ⟨V,hV,hVd,hVw,hVk,hVz⟩ := haux
  have hc' := hr.bounds.2.2.2.1
  have hc : r.c+1 ≤ 117540 := by have := hr.tight; omega
  have hβ := hr.bounds.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hcost,_,hend⟩ := Trace.graph_costs (l:=l) hc
  intro P hP hprime hdim
  let W₀ := incident P T j₀
  let C₀ := (r.c+1:ℚ)/l
  let A₀ := C₀*(34000/l)
  let M₀ := coeff (B₀.chart E) P 2
  have hm : 0 ≤ M₀ := coeff_nonneg hdim.le
  have hC : 0 ≤ C₀ := by unfold C₀;positivity
  have hW : W₀ ⊆ T := incident_sub
  have hz (z : K) (hw : z ∈ W₀) : j₀ z ∈ zeroLocus E P := (mem_incident.mp hw).2
  have hj := hjet.sub hW (le_refl 3)
  have hcur : RateCap (B₀.chart E) P W₀ j₀ (fun _ => 1) 1 C₀ := by
    rcases mode with ⟨hb,hw⟩ | ⟨X₀,Y₀,w₂,hh₁,hy,hy',hy'',hrel⟩
    · exact ((hj.curve hu hi (by omega : b₀<2130706433) he (by omega) (by omega) hr
        (by omega) (by omega)).restrict hP)
    exact hh₁.curves (I₀:=P) hj he hs hv hy
      (fun z hz => hrel z (hW hz)) hr (by omega) (by omega)
  have hbase := hP (Ideal.mem_span_singleton_self U)
  rw [←load_incident]
  have hdir : 4075000000/(l:ℚ)^2 ≤ 4076000000/(l:ℚ)^2 :=
    div_le_div_of_nonneg_right (by norm_num) (by positivity)
  by_cases hh : Cap (load P W₀ j₀ (fun _ => 1)) 2 (A₀*M₀)
  · exact cap_mono hh (fun _ => le_rfl) (mul_le_mul_of_nonneg_right (hcost.trans hdir) hm)
  have hh₀ : Heavy B₀ P W₀ j₀ s v₀ l C₀ 34000 :=
    ⟨hprime,hdim,hz,he.pos,he.horizontal,he.vertical,hC,hcur,by simpa [A₀,M₀] using hh⟩
  obtain ⟨A,R,L,b₁,a,hf,hb₁,ha₁,hmem,hunk,hRk,hdata,h₁,h₂,hL,hcostL,hreg⟩ :=
    hh₀.pick_fast he hj hs hv hd' hu hi hb' hw' hU hu' hbase
      (mode.imp_right (by
        rintro ⟨X₁,Y₁,w,h₁,h₂,h₃,h₄,h₅⟩
        exact ⟨X₁,Y₁,w,h₁,h₂,h₃,h₄,fun z hz => h₅ z (hW hz)⟩))
  let S₀ := W₀.filter (fun z => eval (j₀ z) L ≠ 0)
  have hS : S₀ ⊆ W₀ := filter_subset _ _
  refine cap_mono ?_ (fun _ => le_rfl) (mul_le_mul_of_nonneg_right hend hm)
  refine hcur.discard (d:=2) hC (by decide) le_rfl hprime hdim hL
    (hcostL.allowed he.pos he.horizontal he.vertical) ?_
  by_cases hex : Cap (load P S₀ j₀ (fun _ => 1)) 2 (A₀*M₀)
  · exact cap_mono hex (fun _ => le_rfl) (mul_le_mul_of_nonneg_right hcost hm)
  have hheavy : Heavy B₀ P S₀ j₀ s v₀ l C₀ 34000 :=
    ⟨hprime,hdim,fun z hz' => hz z (hS hz'),he.pos,he.horizontal,he.vertical,hC,hcur.sub hS,
      by simpa [A₀,M₀] using hex⟩
  exact Trace.graph_trim (hj.sub hS (le_refl 3)) he hι hd' hchar hr hn hn' hmax hl h3 ha hs hv hs'
    (Pole.graph_cut he (by omega) (by omega) hr hmax (by omega)) hheavy hq hbase hi hu hb' hw'
    hdata h₁ h₂ (fun z hz => (hreg z (hS hz) (mem_filter.mp hz).2).2)
    hV hVd hVw (fun z hz => hVz _ (hW (hS hz))) hmem hunk
    (fun z hz => (hreg z (hS hz) (mem_filter.mp hz).2).1) hf hb₁ ha₁
    hRk (hU.graph_short hu' (hu.ordinary.trans hb')) hVk

end Aster71
end
