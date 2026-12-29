import ProximityPrize.SubmissionLower.Sky049
import ProximityPrize.SubmissionLower.RevisedRuling
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
/- IrisRulingBox -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {σ ι : Type} [Fintype σ] [Fintype ι]
local notation "A" => MvPolynomial σ Ω
variable {P J : Ideal (MvPolynomial σ Ω)} {B U : MvPolynomial σ Ω}
variable {G : ℕ → MvPolynomial σ Ω} {d w n h : ℕ}
variable {a : ι → ℕ} {E : (Fin 3 ⊕ ι) ≃ σ}
variable {x : K → σ → Ω} {t u : Finset K} {s : K} {g : Decoders}
def Coverage (P : Ideal A) (E : (Fin 3 ⊕ ι) ≃ σ) (d w : ℕ) (a : ι → ℕ) : Prop :=
  ∀ i : σ, MvPolynomial.X i ∈ tile E d w a 2 ∨ ∃ c : Ω, MvPolynomial.X i - C c ∈ P
theorem Coverage.ladder (q : Coverage P E d w a) (hw : w ≤ d)
    (hB : B ∈ tile E d w a 1) (hG : ∀ l ≤ 136556, G l ∈ tile E d w a (5+l)) :
    Ladder P (tile E d w a 2) B G := by
  refine ⟨box_good ..,?_⟩
  intro J hp hj hd
  by_contra! h'
  have h : ∀ i : σ, ∃ c : Ω, MvPolynomial.X i - C c ∈ J := by
    intro i
    rcases q i with h|⟨c,hc⟩
    · by_contra! hn
      exact h' _ hn (fits_box hw h hB hG)
    · exact ⟨c,hj hc⟩
  choose b hb using h
  have hf : zeroLocus Ω J ⊆ {b} := by
    intro y hy
    apply Set.mem_singleton_iff.mpr
    ext i
    have hu := hy _ (hb i)
    rw [map_sub,aeval_X,aeval_C] at hu
    exact sub_eq_zero.mp hu
  exact hd.ne' ((finite_zeroLocus_iff_natDegree_affineHilbertPolynomial_eq_zero J).mp
    ((Set.finite_singleton _).subset hf))
theorem Coverage.price (q : Coverage P E d w a) (hw : w ≤ d)
    (hB : B ∈ tile E d w a 1) (hG : ∀ l ≤ 136556, G l ∈ tile E d w a (5+l))
    (hg : Agreement g s t h) (hd : h ≤ 5485) (hs : u ⊆ t)
    (hc : Reads x g u B G 136556) (hb : ∀ z ∈ u, eval (x z) B ≠ 0)
    (hi : Set.InjOn x ↑u) (hp : J.IsPrime) (hle : P ≤ J) (hdim : dim J = n)
    (hon : ∀ z ∈ u, x z ∈ zeroLocus Ω J) :
    (u.card:ℚ) ≤ 65783^n * mixed J (List.replicate n (tile E d w a 2)) :=
  (q.ladder hw hB hG).total hg hd hs hc hb hi hp hle hdim hon
theorem Coverage.of_coordinates (hw : 1 ≤ w) (hd : 1 ≤ d)
    (ha : ∀ i, 0 < a i ∨ ∃ c : Ω, MvPolynomial.X (seedSlot E i) - C c ∈ P) :
    Coverage P E d w a := by
  intro i
  obtain ⟨i,rfl⟩ := E.surjective i
  rcases i with i|i
  · left
    rw [tile,boxSpace,mem_restrictSupport_iff]
    intro m hm
    rw [support_X,Finset.mem_coe,Finset.mem_singleton] at hm
    subst m
    simp only [box,Set.mem_setOf_eq,xSlot,seedSlot,Finsupp.single_apply,E.injective.eq_iff,
      Sum.inl.injEq,reduceCtorEq,ite_false]
    fin_cases i <;> norm_num <;> omega
  · rcases ha i with h|h
    case inr => exact Or.inr h
    left
    rw [tile,boxSpace,mem_restrictSupport_iff]
    intro m hm
    rw [support_X,Finset.mem_coe,Finset.mem_singleton] at hm
    subst m
    simp only [box,Set.mem_setOf_eq,xSlot,seedSlot,Finsupp.single_apply,E.injective.eq_iff,
      Sum.inr.injEq,reduceCtorEq,ite_false]
    refine ⟨by omega,by omega,?_⟩
    intro j
    split_ifs with h'
    · subst j;omega
    · omega
end Iris71.Geo.Ruling.Tuned
end
end

/- IrisRulingMotor -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
local notation "v" => MvPolynomial.X
local notation "ι" => algebraMap (Polynomial L) BaseField
namespace Motor
variable {M : Motor} {i : ℕ} {y : Polynomial L}
theorem succ_ne72 (h : i+1 ≤ 136556) : (↑(i+1:ℕ):BaseField) ≠ 0 := by
  have hn := nat_ne (n:=i+1) (by omega) (h.trans_lt (by decide))
  intro he
  apply hn
  rw [←map_natCast (algebraMap BaseField Ω),he,map_zero]
theorem correct72 {x : Fin 5 → BaseField} (hx : x 0 = ι y) (hM : M.Regular)
    (he : M.Exact x) (hb : eval x M.B ≠ 0) (hi : i ≤ 136556) :
    eval x (M.num i) = eval x M.B ^ i * ι (Polynomial.hasseDeriv i y) := by
  have hL : eval x M.loss = dX (eval x M.B) := by
    apply mul_left_cancel₀ hb
    rw [←map_mul,←show M.turn M.B = _ from hM,he]
  induction i with
  | zero => rw [num,eval_X,hx,pow_zero,one_mul,Polynomial.hasseDeriv_zero];rfl
  | succ i ih =>
    rw [num,map_mul,eval_C,map_sub,he,map_mul,map_mul,map_natCast,hL,ih (by omega),
      dX_mul,dX_pow,hasse_step]
    apply mul_left_cancel₀ (succ_ne72 hi)
    rw [←mul_assoc,mul_inv_cancel₀ (succ_ne72 hi),one_mul]
    cases i with
    | zero => simp
    | succ i =>
      simp only [Nat.add_sub_cancel,Nat.cast_succ,pow_succ]
      ring
end Motor
end Iris71.Geo.Ruling
end
end

/- IrisRulingImplicit -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
local notation "v" => MvPolynomial.X
local notation "ι" => algebraMap (Polynomial L) BaseField
variable {g : Decoders} {s z : K} {Γ : Finset K} {H : Raw}
theorem Motor.sample72 (M : Motor) (hm : M.Regular)
    (he : M.Exact (physicalPoint g s z))
    (hb : eval (point g s z) (includeRaw M.B) ≠ 0) {i : ℕ} (hi : i ≤ 136556) :
    eval (point g s z) (includeRaw (M.num i)) = eval (point g s z) (includeRaw M.B) ^ i *
      embed (Polynomial.hasseDeriv i (g z)) := by
  rw [←aeval_eq_eval,raw_eval] at hb
  rw [←aeval_eq_eval,raw_eval,raw_eval]
  have hn : eval (physicalPoint g s z) M.B ≠ 0 := fun h => hb (by rw [h,map_zero])
  rw [M.correct72 (y:=liftPoly (g z)) rfl hm he hn hi,map_mul,map_pow,
    liftPoly,Polynomial.hasseDeriv_map]
  rfl
theorem implicit_reads72 (hz : ∀ z ∈ Γ, aeval (point g s z) (includeRaw H) = 0)
    (hb : ∀ z ∈ Γ, eval (point g s z) (includeRaw (implicitMotor H).B) ≠ 0) :
    Tuned.Reads (point g s) g Γ (includeRaw (implicitMotor H).B)
      (fun i => includeRaw ((implicitMotor H).num i)) 136556 := by
  intro z hm i hi
  refine Motor.sample72 _ (implicit_regular _) ?_ (hb z hm) hi
  apply implicit_exact (y:=liftPoly (g z)) (c:=algebraMap K L (z-s)) (n:=p7000)
  have he := hz z hm
  rw [raw_eval,map_eq_zero_iff _ (algebraMap BaseField Ω).injective] at he
  exact he
end Iris71.Geo.Ruling
end
end

/- IrisRulingJet -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset Flow Atlas71
open Atlas71.Multi (mixed)
open Atlas71.Physical (threeSlots)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
local notation "v" => MvPolynomial.X
variable {H : Raw} {d w n h : ℕ} {M : Motor}
variable {J : Ideal JetRing} {g : Decoders} {s : K} {t Γ : Finset K} {F : R}
theorem jets_inj (hg : Agreement g s t h) (hs : Γ ⊆ t) : Set.InjOn (jets g s) ↑Γ := by
  obtain ⟨r,B,V,F,a,q,_⟩ := hg
  intro x hx y hy he
  apply q.inj (hs hx) (hs hy)
  exact embed_injective (congrFun he 0)
theorem jet_price (q : Speed M d w ![0,0]) (hp : J.IsPrime) (hn : dim J = n)
    (hg : Agreement g s t h) (hh : h ≤ 5485) (hs : Γ ⊆ t)
    (hon : ∀ z ∈ Γ, jets g s z ∈ zeroLocus Ω J)
    (hc : Reads (point g s) g Γ (includeRaw M.B) (fun i => includeRaw (M.num i)) 136556)
    (hb : ∀ z ∈ Γ, eval (point g s z) (includeRaw M.B) ≠ 0) :
    (Γ.card:ℚ) ≤ 65783^n * mixed J (List.replicate n (tile threeSlots d w (fun _ => 0) 2)) := by
  obtain ⟨A,hA,ha⟩ := pull_jet q.tile_B
  choose G hG hg' using fun i => pull_jet (q.tile_G i)
  have he : Coverage J threeSlots d w (fun _ => 0) :=
    Coverage.of_coordinates q.positive (q.positive.trans q.range) (fun i => Fin.elim0 i)
  refine he.price q.range hA (fun i _ => hG i) hg hh hs ?_ ?_
    (jets_inj hg hs) hp le_rfl hn hon
  · intro z hz i hi
    rw [jets_eval,jets_eval,hg',ha];exact hc z hz i hi
  intro z hz
  rw [jets_eval,ha];exact hb z hz
theorem static_price (hw : 1 ≤ w) (hd : w ≤ d)
    (hF : includeRaw H ∈ boxSpace slots Ω d w ![0,0]) (hp : J.IsPrime) (hn : dim J = n)
    (hg : Agreement g s t h) (hh : h ≤ 5485) (hs : Γ ⊆ t)
    (hon : ∀ z ∈ Γ, jets g s z ∈ zeroLocus Ω J)
    (hz : ∀ z ∈ Γ, aeval (point g s z) (includeRaw H) = 0)
    (hb : ∀ z ∈ Γ, aeval (point g s z) (pderiv 2 (includeRaw H)) ≠ 0) :
    (Γ.card:ℚ) ≤ 65783^n *
      mixed J (List.replicate n (tile threeSlots (2*d) (2*w) (fun _ => 0) 2)) := by
  have he : ∀ z ∈ Γ, eval (point g s z) (includeRaw (implicitMotor H).B) ≠ 0 :=
    fun z hz => (implicit_sep _).mpr (hb z hz)
  have hq := implicit_speed (bound_raw.mpr hF) hw hd
  have h₂ : (fun i => 2 * (![0,0] : Fin 2 → ℕ) i) = ![0,0] := by
    ext i;fin_cases i <;> simp
  rw [h₂] at hq
  exact jet_price hq hp hn hg hh hs hon (implicit_reads72 hz he) he
theorem jet_mass (hw : 1 ≤ w) (hd : w ≤ d) (hF : Bound H d w ![0,0])
    (hp : J.IsPrime) (hn : dim J = 1) (hg : Agreement g s t h) (hh : h ≤ 5485) (hs : Γ ⊆ t)
    (hz : ∀ z ∈ Γ, aeval (point g s z) (includeRaw H) = 0)
    (hb : ∀ z ∈ Γ, aeval (point g s z) (pderiv 2 (includeRaw H)) ≠ 0) :
    mass (jets g s) Γ 1 J ≤ 65783 * mixed J [stage d w] := by
  have he : ∀ z ∈ Γ, eval (point g s z) (includeRaw (implicitMotor H).B) ≠ 0 :=
    fun z hz => (implicit_sep _).mpr (hb z hz)
  have hc := implicit_reads72 hz he
  have hq := implicit_speed hF hw hd
  have h₂ : (fun i => 2 * (![0,0] : Fin 2 → ℕ) i) = ![0,0] := by
    ext i;fin_cases i <;> simp
  rw [h₂] at hq
  obtain ⟨A,hA,ha⟩ := pull_jet hq.tile_B
  choose G hG hg' using fun i => pull_jet (hq.tile_G i)
  have hh' : Coverage J threeSlots (2*d) (2*w) (fun _ => 0) :=
    Coverage.of_coordinates hq.positive (hq.positive.trans hq.range) (fun i => Fin.elim0 i)
  have hu := hh'.ladder hq.range hA (fun i _ => hG i)
  rw [←pow_one (65783:ℚ)]
  refine hu.mass_bound hg hh hs ?_ ?_ (jets_inj hg hs) hp le_rfl hn
  · intro z hz i hi
    rw [jets_eval,jets_eval,hg',ha];exact hc z hz i hi
  intro z hz
  rw [jets_eval,ha];exact he z hz
end Iris71.Geo.Ruling.Tuned
end
end
/- IrisRulingVisible -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices
open scoped Classical
variable {H : Raw} {d w h : ℕ} {J : Ideal JetRing}
variable {g : Decoders} {s : K} {t Γ : Finset K} {f : JetRing}
theorem first_partial (hf : f ∈ J) {y : Fin 3 → Ω} (hy : y ∈ zeroLocus Ω J)
    (hv : visible f y) : ∃ i, partials f i ∈ J ∧ partials f (i+1) ∉ J := by
  by_contra! hn
  have he (i : ℕ) : partials f i ∈ J := by
    induction i with
    | zero => exact hf
    | succ i ih => exact hn i ih
  obtain ⟨i,hi⟩ := hv
  exact hi (hy _ (he i))
theorem visible_curve (hw : 1 ≤ w) (hd : w ≤ d) (hf : includeRaw H = fromJet f)
    (hq : Bound H d w ![0,0]) (hp : J.IsPrime) (hn : dim J = 1) (hm : f ∈ J)
    (hg : Agreement g s t h) (hh : h ≤ 5485) (hs : Γ ⊆ t)
    (hv : ∀ z ∈ Γ, visible f (jets g s z)) :
    mass (jets g s) Γ 1 J ≤ 65784 * mixed J [stage d w] := by
  let U := Γ.filter fun z => jets g s z ∈ zeroLocus Ω J
  have hu : U ⊆ Γ := filter_subset _ _
  have hu' (z : K) (hz : z ∈ U) : jets g s z ∈ zeroLocus Ω J := (mem_filter.mp hz).2
  rw [mass_filter]
  change mass _ U _ _ ≤ _
  have hd' : ProperList [stage d w] := by simpa [ProperList] using stage_good d w
  rcases U.eq_empty_or_nonempty with he|⟨z,hz⟩
  · rw [he,mass,sum_empty]
    exact mul_nonneg (by norm_num) (mixed_nonneg hd' hn.le)
  obtain ⟨i,hi,hi'⟩ := first_partial hm (hu' z hz) (hv z (hu hz))
  let p z := aeval (jets g s z) (partials f (i+1)) = 0
  let V := U.filter p
  let W := U.filter fun z => ¬p z
  have h₀ : V ⊆ U := filter_subset _ _
  have h₁ : W ⊆ U := filter_subset _ _
  have h₂ : mass (jets g s) V 1 J ≤ mixed J [stage d w] :=
    mass_curve hp hn (jets_inj hg (h₀.trans (hu.trans hs))) (stage_good d w)
      (partials_mem hf hq (i+1)) hi' (fun _ hz => (mem_filter.mp hz).2)
  obtain ⟨F,hF,hb⟩ := partials_raw hf hq i
  have h₃ : mass (jets g s) W 1 J ≤ 65783 * mixed J [stage d w] := by
    refine jet_mass hw hd hb hp hn hg hh (h₁.trans (hu.trans hs)) ?_ ?_
    · intro z hz
      rw [hF,partials_eval];exact hu' z (h₁ hz) _ hi
    intro z hz
    rw [hF,partials_from,partials_eval];exact (mem_filter.mp hz).2
  rw [mass_subdivide J _ U 1 p]
  change mass (jets g s) V 1 J + mass (jets g s) W 1 J ≤ _
  linarith only [h₂,h₃]
theorem visible_singular (hw : 1 ≤ w) (hd : w ≤ d) (hf : includeRaw H = fromJet f)
    (hq : Bound H d w ![0,0]) (hp : J.IsPrime) (hn : dim J = 2) (hm : f ∈ J)
    (hu : pderiv 2 f ∉ J) (hg : Agreement g s t h) (hh : h ≤ 5485) (hs : Γ ⊆ t)
    (hz : ∀ z ∈ Γ, jets g s z ∈ zeroLocus Ω J)
    (hv : ∀ z ∈ Γ, visible f (jets g s z))
    (he : ∀ z ∈ Γ, aeval (jets g s z) (pderiv 2 f) = 0) :
    (Γ.card:ℚ) ≤ 65784 / 4 * mixed J [stage d w,stage d w] := by
  obtain ⟨L,hL⟩ := proper_cut (n:=1) hp hu hn
  have hl : ProperList [stage d w] := by simpa [ProperList] using stage_good d w
  have hc : ∀ I ∈ L, mass (jets g s) Γ 1 I ≤ 65784 * mixed I [stage d w] := by
    intro I hi
    obtain ⟨hi',hj,_,hd'⟩ := hL.has I hi
    exact visible_curve hw hd hf hq hi' hd' (hj hm) hg hh hs hv
  obtain ⟨H₁,he₁,hb₁⟩ := partials_raw hf hq 1
  have h₁ := bound_raw.mp hb₁
  rw [he₁,fromJet_mem] at h₁
  have ha := box_good Atlas71.Physical.threeSlots Ω d w (fun _ => 0)
  have hi : (boxSpace Atlas71.Physical.threeSlots Ω d w (fun _ => 0))^4 ≤ stage d w := by
    unfold stage tile
    rw [show 2*(2*d) = 4*d by omega,show 2*(2*w) = 4*w by omega]
    intro u h
    exact box_pow Atlas71.Physical.threeSlots h
  have hu' := mixed_mono hl hn.le (ha.pow 4) (stage_good d w) hi
  rw [mixed_pow hl hn.le ha 4,Nat.cast_ofNat] at hu'
  have ht := mass_cut hL hl rfl ha h₁ hc (by norm_num)
    (fun z hz => thick_one.mpr (he z hz))
  rw [Nat.cast_one,one_mul] at ht
  linarith only [hu',ht,mass_card hp hn hz]
end Iris71.Geo.Ruling.Tuned
end
end

/- IrisRulingVertical -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices
open scoped Classical
variable {f : JetRing} {y : Fin 3 → Ω} {g : Decoders} {s : K} {t Γ : Finset K}
variable {J : Ideal JetRing} {h : ℕ}
local notation "v" => MvPolynomial.X
local notation "std" => standard (Fin 3) Ω
theorem invisible_count (hp : J.IsPrime) (hn : dim J = 2) (he : J = Ideal.span {f})
    (hu : pderiv 2 f ∉ J) (hd : f.totalDegree < p7000)
    (hg : Agreement g s t h) (hs : Γ ⊆ t) (hv : ∀ z ∈ Γ, ¬visible f (jets g s z)) :
    (Γ.card:ℚ) ≤ (f.totalDegree:ℚ)^2 := by
  obtain ⟨L,hl⟩ := proper_cut (n:=1) hp hu hn
  have hi : Γ.card ≤ L.toFinset.card := by
    apply Finset.card_le_card_of_injOn (fun z => vertical (jets g s z))
    · exact fun z hz => List.mem_toFinset.mpr (vertical_member hp hn he hu hd (hv z hz) hl)
    obtain ⟨r,A,B,F,a,q,_⟩ := hg
    intro z hz z' hz' h
    exact q.inj (hs hz) (hs hz') (embed_injective (vertical_anchor h))
  have hv' : ProperList [std] := by simpa [ProperList] using standard_good (Fin 3) Ω
  have hs' : (L.length:ℚ) ≤ (L.map (fun I => mixed I [std])).sum := by
    have hh := hl.has
    clear hi hl
    induction L with
    | nil => simp
    | cons I L ih =>
      obtain ⟨hI,_,_,hd'⟩ := hh I (List.mem_cons_self ..)
      simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_one]
      linarith only [jet_line_pos hI hd',ih (fun _ hi => hh _ (List.mem_cons_of_mem _ hi))]
  have hm : pderiv 2 f ∈ std^f.totalDegree := by
    rw [standard_pow,mem_restrictTotalDegree]
    exact (partial_smaller (fun h => hu (h.symm ▸ J.zero_mem))).le
  have ht := hl.globals [std] _ hv' rfl ((standard_good ..).pow _) hm
  have hf : f ≠ 0 := fun h => hu (by rw [h,map_zero];exact J.zero_mem)
  have h₁ := ordinary_deg J
  rw [deg,hn,List.replicate_succ,List.replicate_succ,List.replicate_zero,he,
    affineDegree_span_singleton hf] at h₁
  rw [mixed_pow hv' hn.le (standard_good ..),he,h₁,←sq] at ht
  exact le_trans (by exact_mod_cast (hi.trans L.toFinset_card_le)) (hs'.trans ht)
end Iris71.Geo.Ruling.Tuned
end
end

/- IrisRulingSingular -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices
open scoped Classical
variable {H : Raw} {f : JetRing} {g : Decoders} {s : K} {t Γ : Finset K}
variable {J : Ideal JetRing} {d w h : ℕ}
theorem singular_price (hw : 1 ≤ w) (hd : w ≤ d) (hf : includeRaw H = fromJet f)
    (hq : Bound H d w ![0,0]) (hp : J.IsPrime) (hn : dim J = 2)
    (he : J = Ideal.span {f}) (hu : pderiv 2 f ∉ J) (hc : f.totalDegree < p7000)
    (hg : Agreement g s t h) (hh : h ≤ 5485) (hs : Γ ⊆ t)
    (hz : ∀ z ∈ Γ, jets g s z ∈ zeroLocus Ω J)
    (h₀ : ∀ z ∈ Γ, aeval (point g s z) (pderiv 2 (includeRaw H)) = 0) :
    (Γ.card:ℚ) ≤ 65784 / 4 * mixed J [stage d w,stage d w] + (f.totalDegree:ℚ)^2 := by
  let p z := visible f (jets g s z)
  let U := Γ.filter p
  let W := Γ.filter fun z => ¬p z
  have hU : U ⊆ Γ := filter_subset _ _
  have hW : W ⊆ Γ := filter_subset _ _
  have hF : f ∈ J := by rw [he];exact Ideal.mem_span_singleton_self _
  have hu' : ∀ z ∈ U, aeval (jets g s z) (pderiv 2 f) = 0 := by
    intro z hz
    have hm := h₀ z (hU hz)
    rw [hf,show pderiv 2 (fromJet f) = fromJet (pderiv 2 f) from pderiv_rename jet_inj 2 f,
      partials_eval] at hm
    exact hm
  have h₁ := visible_singular hw hd hf hq hp hn hF hu hg hh (hU.trans hs)
    (fun z h => hz z (hU h)) (fun z h => (mem_filter.mp h).2) hu'
  have h₂ := invisible_count hp hn he hu hc hg (hW.trans hs) (fun z h => (mem_filter.mp h).2)
  refine le_trans (le_of_eq ?_) (add_le_add h₁ h₂)
  exact_mod_cast (card_filter_add_card_filter_not p).symm
end Iris71.Geo.Ruling.Tuned
end
end
