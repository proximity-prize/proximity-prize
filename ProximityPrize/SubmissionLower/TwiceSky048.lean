-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.TwiceSky047
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisRulingSpeed -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open MvPolynomial Finset Flow _root_.Twice.Atlas71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
local notation "v" => MvPolynomial.X
variable {H : Raw} {d w m n : ℕ} {a b : Fin 2 → ℕ} {M : Motor}
structure Speed (M : Motor) (d w : ℕ) (a : Fin 2 → ℕ) : Prop where
  positive : 1 ≤ w
  range : w ≤ d
  denominator : Bound M.B d (w-1) a
  force : Bound M.force d (w+2) a
  loss : Bound M.loss d w a
theorem Speed.num (q : Speed M d w a) (i : ℕ) :
    Bound (M.num i) ((5+i)*d) ((5+i)*w) (fun j => (5+i)*a j) := by
  have h₀ := q.positive
  have h₁ := q.range
  induction i with
  | zero =>
    rw [Motor.num]
    apply bound_iff.mpr
    intro e he
    rw [support_X,mem_singleton] at he
    subst e
    simp
    omega
  | succ i ih =>
    have h₂ : 2 ≤ (5+i)*w := by rw [add_mul];omega
    rw [Motor.num,Motor.turn,←add_assoc]
    simp only [Nat.add_mul (5+i) 1,one_mul]
    apply Bound.const_mul
    apply Bound.sub
    · apply Bound.sub
      · exact (q.denominator.mul ih.move).mono (by omega) (by omega)
          (fun j => by omega)
      exact (q.force.mul ih.third).mono (by omega) (by omega)
        (fun j => by omega)
    exact ((q.loss.nat_mul i).mul ih).mono (by omega) (by omega)
      (fun j => by omega)
theorem Speed.tile_B (q : Speed M d w a) : includeRaw M.B ∈ tile slots d w a 1 := by
  simp only [tile,one_mul]
  exact bound_raw.mp (q.denominator.mono_idx (Nat.sub_le ..))
theorem Speed.tile_G (q : Speed M d w a) (i : ℕ) :
    includeRaw (M.num i) ∈ tile slots d w a (5+i) := bound_raw.mp (q.num i)
theorem implicit_speed (h : Bound H d w a) (hw : 1 ≤ w) (hd : w ≤ d) :
    Speed (implicitMotor H) (2*d) (2*w) (fun i => 2*a i) := by
  refine ⟨by omega,by omega,?_,?_,?_⟩
  · simp only [implicitMotor,sq]
    exact (h.third.mul h.third).mono (by omega) (by omega) (fun i => by omega)
  · exact (h.third.mul h.move).mono (by omega) (by omega) (fun i => by omega)
  apply Bound.two_mul
  exact Bound.sub
    ((h.third.mul h.third.move).mono (by omega) (by omega) (fun i => by omega))
    ((h.move.mul h.third.third).mono (by omega) (by omega) (fun i => by omega))
theorem active_speed (h : Bound H d w a) (hw : 1 ≤ w) (hd : w ≤ d) :
    Speed (activeMotor H) d w a := by
  refine ⟨hw,hd,h.second.two_mul,h.move.move,?_⟩
  exact h.second.two_mul.move.mono_idx (by omega)
end Iris71.Geo.Ruling
end
end

/- IrisRulingPrice -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset Flow _root_.Twice.Atlas71
open Atlas71.Multi (mixed)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
local notation "v" => MvPolynomial.X
variable {H : Raw} {d w n h : ℕ} {a : Fin 2 → ℕ} {M : Motor}
variable {P : Ideal R} {g : Decoders} {s : K} {t Γ : Finset K}
theorem Speed.price (q : Speed M d w a) (hp : P.IsPrime) (hn : dim P = n)
    (ha : ∀ i, 0 < a i ∨ ∃ c : Ω, v (seedSlot slots i) - C c ∈ P)
    (hg : Geo.Packet g s t h) (hh : h ≤ 5433) (hs : Γ ⊆ t) (hon : On g s P Γ)
    (hc : Reads (point g s) g Γ (includeRaw M.B) (fun i => includeRaw (M.num i)) 136504)
    (hb : ∀ z ∈ Γ, eval (point g s z) (includeRaw M.B) ≠ 0) :
    (Γ.card:ℚ) ≤ 65611^n * mixed P (List.replicate n (tile slots d w a 2)) :=
  (Coverage.of_coordinates q.positive (q.positive.trans q.range) ha).price q.range
    q.tile_B (fun i _ => q.tile_G i) hg hh hs hc hb (point_injective g s).injOn
    hp le_rfl hn hon
theorem implicit_sep (z : K) :
    eval (point g s z) (includeRaw (implicitMotor H).B) ≠ 0 ↔
      aeval (point g s z) (pderiv 2 (includeRaw H)) ≠ 0 := by
  simp only [implicitMotor,map_pow,includeRaw,pderiv_map,aeval_eq_eval,ne_eq,
    pow_eq_zero_iff (by decide : (2:ℕ) ≠ 0)]
theorem implicit_price (hw : 1 ≤ w) (hd : w ≤ d)
    (hF : includeRaw H ∈ boxSpace slots Ω d w a) (hp : P.IsPrime) (hn : dim P = n)
    (ha : ∀ i, 0 < a i ∨ ∃ c : Ω, v (seedSlot slots i) - C c ∈ P)
    (hg : Geo.Packet g s t h) (hh : h ≤ 5433) (hs : Γ ⊆ t) (hon : On g s P Γ)
    (hz : ∀ z ∈ Γ, aeval (point g s z) (includeRaw H) = 0)
    (hb : ∀ z ∈ Γ, aeval (point g s z) (pderiv 2 (includeRaw H)) ≠ 0) :
    (Γ.card:ℚ) ≤ 65611^n *
      mixed P (List.replicate n (tile slots (2*d) (2*w) (fun i => 2*a i) 2)) := by
  have ha' : ∀ i, 0 < 2*a i ∨ ∃ c : Ω, v (seedSlot slots i) - C c ∈ P := by
    intro i
    rcases ha i with h|h
    · exact .inl (by omega)
    · exact .inr h
  have he : ∀ z ∈ Γ, eval (point g s z) (includeRaw (implicitMotor H).B) ≠ 0 :=
    fun z hz => (implicit_sep _).mpr (hb z hz)
  exact (implicit_speed (bound_raw.mpr hF) hw hd).price hp hn ha' hg hh hs hon
    (implicit_reads hz he) he
end Iris71.Geo.Ruling
end
end

/- IrisRulingJet -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset Flow _root_.Twice.Atlas71
open Atlas71.Multi (mixed)
open _root_.Twice.Atlas71.Physical (threeSlots)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
local notation "v" => MvPolynomial.X
variable {H : Raw} {d w n h : ℕ} {M : Motor}
variable {J : Ideal JetRing} {g : Decoders} {s : K} {t Γ : Finset K} {F : R}
def jets (g : Decoders) (s z : K) : Fin 3 → Ω := point g s z ∘ xSlot slots
theorem jets_inj (hg : Geo.Packet g s t h) (hs : Γ ⊆ t) : Set.InjOn (jets g s) ↑Γ := by
  obtain ⟨r,B,V,F,a,q,_⟩ := hg
  intro x hx y hy he
  apply q.inj (hs hx) (hs hy)
  exact embed_injective (congrFun he 0)
theorem jets_eval (g : Decoders) (s z : K) (F : JetRing) :
    eval (jets g s z) F = eval (point g s z) (fromJet F) :=
  (eval_rename _ _ _).symm
theorem pull_jet (hf : F ∈ tile slots d w ![0,0] n) :
    ∃ f : JetRing, f ∈ tile threeSlots d w (fun _ => 0) n ∧ fromJet f = F := by
  have hh : (fun i => n * (![0,0] : Fin 2 → ℕ) i) = ![0,0] := by
    ext i;fin_cases i <;> simp
  rw [tile,hh,←carry_box] at hf
  obtain ⟨f,hm,he⟩ := hf
  exact ⟨f,by simp only [tile,mul_zero];exact hm,he⟩
theorem Speed.jet_price (q : Speed M d w ![0,0]) (hp : J.IsPrime) (hn : dim J = n)
    (hg : Geo.Packet g s t h) (hh : h ≤ 5433) (hs : Γ ⊆ t)
    (hon : ∀ z ∈ Γ, jets g s z ∈ zeroLocus Ω J)
    (hc : Reads (point g s) g Γ (includeRaw M.B) (fun i => includeRaw (M.num i)) 136504)
    (hb : ∀ z ∈ Γ, eval (point g s z) (includeRaw M.B) ≠ 0) :
    (Γ.card:ℚ) ≤ 65611^n * mixed J (List.replicate n (tile threeSlots d w (fun _ => 0) 2)) := by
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
    (hg : Geo.Packet g s t h) (hh : h ≤ 5433) (hs : Γ ⊆ t)
    (hon : ∀ z ∈ Γ, jets g s z ∈ zeroLocus Ω J)
    (hz : ∀ z ∈ Γ, aeval (point g s z) (includeRaw H) = 0)
    (hb : ∀ z ∈ Γ, aeval (point g s z) (pderiv 2 (includeRaw H)) ≠ 0) :
    (Γ.card:ℚ) ≤ 65611^n *
      mixed J (List.replicate n (tile threeSlots (2*d) (2*w) (fun _ => 0) 2)) := by
  have he : ∀ z ∈ Γ, eval (point g s z) (includeRaw (implicitMotor H).B) ≠ 0 :=
    fun z hz => (implicit_sep _).mpr (hb z hz)
  have hq := implicit_speed (bound_raw.mpr hF) hw hd
  have h₂ : (fun i => 2 * (![0,0] : Fin 2 → ℕ) i) = ![0,0] := by
    ext i;fin_cases i <;> simp
  rw [h₂] at hq
  exact hq.jet_price hp hn hg hh hs hon (implicit_reads hz he) he
end Iris71.Geo.Ruling
end
end

/- IrisRulingGraph -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset Flow
open Atlas71.Multi (deriv_degree)
local notation "v" => MvPolynomial.X
variable {H : Raw} {d : ℕ} {P : Ideal R} {F R₀ D N Q : R}
theorem freeW_add (h : degreeOf 2 F = 0) (h' : degreeOf 2 Q = 0) :
    degreeOf 2 (F+Q) = 0 := Nat.eq_zero_of_le_zero ((degreeOf_add_le ..).trans (max_le h.le h'.le))
theorem freeW_mul (h : degreeOf 2 F = 0) (h' : degreeOf 2 Q = 0) :
    degreeOf 2 (F*Q) = 0 := Nat.eq_zero_of_le_zero ((degreeOf_mul_le ..).trans (by rw [h,h']))
theorem freeW_pow (h : degreeOf 2 F = 0) (n : ℕ) :
    degreeOf 2 (F^n) = 0 := Nat.eq_zero_of_le_zero ((degreeOf_pow_le ..).trans (by simp [h]))
theorem clear_W (hq : Q = N + v 2*D) (hd : degreeOf 2 D = 0) (hn : degreeOf 2 N = 0) (F : R) :
    ∃ (n : ℕ) (q f : R), degreeOf 2 f = 0 ∧ F*D^n = q*Q+f := by
  induction F using MvPolynomial.induction_on with
  | C c => exact ⟨0,0,C c,degreeOf_C ..,by simp⟩
  | add g h hg hh =>
    obtain ⟨m,q,f,hf,he⟩ := hg
    obtain ⟨n,r,k,hk,hv⟩ := hh
    refine ⟨m+n,q*D^n+r*D^m,f*D^n+k*D^m,
      freeW_add (freeW_mul hf (freeW_pow hd _)) (freeW_mul hk (freeW_pow hd _)),?_⟩
    rw [pow_add]
    linear_combination D^n * he + D^m * hv
  | mul_X g i hg =>
    obtain ⟨m,q,f,hf,he⟩ := hg
    by_cases hi : i = 2
    · subst i
      refine ⟨m+1,q*v 2*D+f,-(f*N),by rw [degreeOf_neg];exact freeW_mul hf hn,?_⟩
      rw [pow_succ]
      linear_combination v 2*D * he - f*hq
    refine ⟨m,q*v i,f*v i,freeW_mul hf (degreeOf_X_of_ne (Ne.symm hi)),?_⟩
    linear_combination v i * he
structure Graph (P : Ideal R) (H : Raw) : Prop where
  prime : P.IsPrime
  free : degreeOf 2 H = 0
  test : ∀ f : R, degreeOf 2 f = 0 → (f ∈ P ↔ includeRaw H ∣ f)
  live : includeRaw (Flow.slope H) ∉ P
  law : includeRaw (move H) ∈ P
theorem graph_of_plane (hp : P.IsPrime) (q : PlaneLaw P F d) (l : Lift F H)
    (hy : 0 < planeY F) (hl : planeY F < p7000)
    (he : F ∣ includeRaw H) (hz : includeRaw (move H) ∈ P) : Graph P H := by
  obtain ⟨a,ha,hα⟩ := l.proportional he
  obtain ⟨hw,hn⟩ := l.regular hy hl q.free he
  refine ⟨hp,(l.fits q.free).free,?_,fun h => hn ((q.test _ hw).mp h),hz⟩
  intro f hf
  rw [q.test f hf,hα]
  refine ⟨fun h => dvd_trans ?_ h,fun h => dvd_trans (dvd_mul_left ..) h⟩
  exact ⟨C a⁻¹,by rw [mul_right_comm,←map_mul,mul_inv_cancel₀ ha,map_one,one_mul]⟩
theorem Graph.main (q : Graph P H) : includeRaw H ∈ P :=
  (q.test _ ((raw_var _ _).trans q.free)).mpr dvd_rfl
theorem Graph.eliminate (q : Graph P H) (hf : F ∈ P) :
    ∃ (n : ℕ) (A B : R), F*includeRaw (Flow.slope H ^ n) =
      A*includeRaw (move H)+B*includeRaw H := by
  have h₀ : degreeOf 2 (pderivX H) = 0 := Nat.eq_zero_of_le_zero
    (degreeOf_le_iff.mpr fun _ h => degreeOf_le_iff.mp q.free.le _ (support_pderivX_subset H h))
  have h₁ (i : Fin 5) : degreeOf 2 (pderiv i H) = 0 :=
    Nat.eq_zero_of_le_zero ((deriv_degree _ _ H).trans q.free.le)
  have hD : degreeOf 2 (includeRaw (Flow.slope H)) = 0 := by
    rw [raw_var,Flow.slope,two_mul]
    exact Nat.eq_zero_of_le_zero ((degreeOf_add_le ..).trans (max_le (h₁ 1).le (h₁ 1).le))
  have hN : degreeOf 2 (includeRaw (drift H)) = 0 := by
    rw [drift,map_add,map_mul,show includeRaw (v 1) = v 1 from map_X ..]
    exact freeW_add ((raw_var ..).trans h₀)
      (freeW_mul (degreeOf_X_of_ne (by decide)) ((raw_var ..).trans (h₁ 0)))
  have hQ : includeRaw (move H) = includeRaw (drift H) + v 2*includeRaw (Flow.slope H) := by
    rw [move,map_add,map_mul,show includeRaw (v 2) = v 2 from map_X ..]
  obtain ⟨n,A,f,hw,he⟩ := clear_W hQ hD hN F
  have hm : f ∈ P := by
    apply (P.add_mem_iff_right (P.mul_mem_left A q.law)).mp
    rw [←he];exact P.mul_mem_right _ hf
  obtain ⟨B,hB⟩ := (q.test _ hw).mp hm
  exact ⟨n,A,B,by rw [map_pow,he,hB,mul_comm _ B]⟩
end Iris71.Geo.Ruling
end
end

/- IrisRulingTangent -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Flow
variable {H f g : Raw} {P : Ideal R} {F : R} {M : Motor}
theorem Motor.turn_add (M : Motor) (f g : Raw) : M.turn (f+g) = M.turn f+M.turn g := by
  simp only [Motor.turn,move,drift,Flow.slope,pderivX_add,map_add]
  ring
theorem Graph.decompose (q : Graph P H) (hf : F ∈ P) (l : Ω →ₗ[BaseField] BaseField) :
    ∃ (n : ℕ) (A B : Raw), extract l F * (Flow.slope H)^n = A*move H+B*H := by
  obtain ⟨n,A,B,he⟩ := q.eliminate hf
  have hh := congrArg (extract l) he
  rw [extract_add,extract_mul,extract_mul,extract_mul] at hh
  exact ⟨n,_,_,hh⟩
theorem Graph.contract (q : Graph P H) (hf : F ∈ P) (l : Lift F f) : includeRaw f ∈ P := by
  obtain ⟨L,rfl⟩ := l.source
  obtain ⟨n,A,B,he⟩ := q.decompose hf L
  have hm : includeRaw (extract L F) * includeRaw (Flow.slope H)^n ∈ P := by
    rw [←map_pow,←map_mul,he,map_add,map_mul,map_mul]
    exact P.add_mem (P.mul_mem_left _ q.law) (P.mul_mem_left _ q.main)
  exact (q.prime.mem_or_mem hm).resolve_right fun h => q.live (q.prime.mem_of_pow_mem n h)
theorem unit_projection : ∃ l : Ω →ₗ[BaseField] BaseField, l 1 = 1 := by
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_ne_zero BaseField (one_ne_zero : (1:Ω) ≠ 0)
  exact ⟨(l 1)⁻¹ • l,by rw [LinearMap.smul_apply,smul_eq_mul,inv_mul_cancel₀ hl]⟩
theorem Graph.raw_decompose (q : Graph P H) (hf : includeRaw f ∈ P) :
    ∃ (n : ℕ) (A B : Raw), f * (Flow.slope H)^n = A*move H+B*H := by
  obtain ⟨l,hl⟩ := unit_projection
  have he : extract l (includeRaw f) = f := by
    have hh := extract_mul l (C 1) f
    rw [extract_C,hl,map_one,map_one,one_mul,one_mul] at hh
    exact hh
  rw [←he]
  exact q.decompose hf l
theorem Graph.tangent (q : Graph P H) (hf : f ∈ P.comap includeRaw) :
    (activeMotor H).turn f ∈ P.comap includeRaw := by
  let J := P.comap includeRaw
  have hp := q.prime.comap includeRaw
  have hm : H ∈ J := q.main
  have hq : move H ∈ J := q.law
  have h₁ : (activeMotor H).turn H ∈ J := by
    have hw : pderiv 2 H = 0 :=
      pderiv_eq_zero_of_notMem_vars (fun h => mem_vars_iff_degreeOf_ne_zero.mp h q.free)
    rw [Motor.turn,hw,mul_zero,sub_zero];exact J.mul_mem_left _ hq
  have h₂ : (activeMotor H).turn (move H) = 0 := by
    simp only [Motor.turn,activeMotor,active_slope q.free];ring
  obtain ⟨n,A,B,he⟩ := q.raw_decompose (f:=f) hf
  have hh : (activeMotor H).turn (f * (Flow.slope H)^n) ∈ J := by
    rw [he,Motor.turn_add,Motor.turn_mul,Motor.turn_mul,h₂,mul_zero,add_zero]
    exact J.add_mem (J.mul_mem_left _ hq)
      (J.add_mem (J.mul_mem_left _ hm) (J.mul_mem_left _ h₁))
  rw [Motor.turn_mul] at hh
  have h₃ := (J.add_mem_iff_left (J.mul_mem_right _ hf)).mp hh
  exact (hp.mem_or_mem h₃).resolve_right fun h => q.live (hp.mem_of_pow_mem n h)
end Iris71.Geo.Ruling
end
end

/- IrisRulingTransfer -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Flow
variable {H f g : Raw} {P : Ideal R} {F : R} {M N : Motor} {J : Ideal Raw}
structure Along (J : Ideal Raw) (M N : Motor) : Prop where
  prime : J.IsPrime
  left : M.Regular
  right : N.Regular
  tangent : ∀ {f : Raw}, f ∈ J → M.turn f ∈ J
  live : N.B ∉ J
  pair : ∀ v, N.B * M.turn v - M.B * N.turn v ∈ J
theorem Along.denom (q : Along J M N) : M.turn N.B - M.B*N.loss ∈ J := by
  have h := q.pair N.B
  rw [show N.turn N.B = _ from q.right,mul_left_comm M.B] at h
  refine (q.prime.mem_or_mem ?_).resolve_left q.live
  rw [mul_sub]
  exact h
def gap (M N : Motor) (i : ℕ) : Raw := N.B^i * M.num i - M.B^i * N.num i
theorem gap_step (h : M.Regular) (i : ℕ) :
    gap M N (i+1) = C (↑(i+1:ℕ):BaseField)⁻¹ *
      (N.B * M.turn (gap M N i) -
        (i:Raw)*(N.B*M.loss + M.B*N.loss)*gap M N i +
        M.B^i*(N.B*M.turn (N.num i) - M.B*N.turn (N.num i)) -
        (i:Raw)*N.B^i*M.num i*(M.turn N.B-M.B*N.loss)) := by
  rw [gap,gap,Motor.turn_sub,Motor.turn_mul,Motor.turn_mul,Motor.turn_pow,Motor.turn_pow,
    show M.turn M.B = _ from h,Motor.num,Motor.num]
  cases i with
  | zero => simp;ring
  | succ i =>
    simp only [Nat.add_sub_cancel,pow_succ,Nat.cast_succ]
    ring
theorem Along.gaps (q : Along J M N) (i : ℕ) : gap M N i ∈ J := by
  induction i with
  | zero => simp [gap,Motor.num]
  | succ i ih =>
    rw [gap_step q.left]
    apply J.mul_mem_left
    exact J.sub_mem (J.add_mem (J.sub_mem (J.mul_mem_left _ (q.tangent ih)) (J.mul_mem_left _ ih))
      (J.mul_mem_left _ (q.pair _))) (J.mul_mem_left _ q.denom)
theorem Graph.along (q : Graph P H) (hf : includeRaw f ∈ P)
    (hb : includeRaw (pderiv 2 f) ∉ P) :
    Along (P.comap includeRaw) (activeMotor H) (implicitMotor f) := by
  let J := P.comap includeRaw
  have hp := q.prime.comap includeRaw
  refine ⟨hp,active_regular q.free,implicit_regular _,fun h => q.tangent h,
    fun h => hb (hp.mem_of_pow_mem 2 h),?_⟩
  intro v
  have hh : (activeMotor H).turn f ∈ J := q.tangent hf
  have he := J.mul_mem_left (pderiv 2 f * pderiv 2 v) hh
  convert he using 1
  simp only [implicitMotor,Motor.turn]
  ring
theorem Graph.recover (q : Graph P H) (hf : includeRaw f ∈ P)
    (hb : includeRaw (pderiv 2 f) ∉ P) {x : Fin 5 → Ω} (hx : x ∈ zeroLocus Ω P)
    (hi : eval x (includeRaw (implicitMotor f).B) ≠ 0) (n : ℕ) (v : Ω)
    (h : eval x (includeRaw ((implicitMotor f).num n)) =
      eval x (includeRaw (implicitMotor f).B)^n * v) :
    eval x (includeRaw ((activeMotor H).num n)) = eval x (includeRaw (activeMotor H).B)^n * v := by
  have he := hx _ (show includeRaw (gap (activeMotor H) (implicitMotor f) n) ∈ P from
    (q.along hf hb).gaps n)
  rw [aeval_eq_eval,gap] at he
  simp only [map_sub,map_mul,map_pow,h] at he
  exact mul_left_cancel₀ (pow_ne_zero n hi) ((sub_eq_zero.mp he).trans (mul_left_comm ..))
end Iris71.Geo.Ruling
end
end

/- IrisRulingMoved -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset Flow _root_.Twice.Atlas71
open Atlas71.Multi (mixed)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
local notation "v" => MvPolynomial.X
variable {H f : Raw} {d w n h : ℕ} {a : Fin 2 → ℕ} {M : Motor}
variable {P J : Ideal R} {g : Decoders} {s : K} {t Γ Λ : Finset K} {x : K → Fin 5 → Ω}
def Agrees (x : K → Fin 5 → Ω) (g : Decoders) (s : K) (Γ : Finset K) : Prop :=
  ∀ z ∈ Γ, x z ∘ xSlot slots = jets g s z
theorem Agrees.inj (e : Agrees x g s Γ) (hg : Geo.Packet g s t h) (hs : Γ ⊆ t) :
    Set.InjOn x ↑Γ := by
  intro z hz y hy he
  apply jets_inj hg hs hz hy
  rw [←e z hz,←e y hy,he]
theorem Agrees.static (e : Agrees x g s Γ) {F : R} {i : ℕ}
    (ha : F ∈ tile slots d w ![0,0] i) (z : K) (hz : z ∈ Γ) :
    eval (x z) F = eval (point g s z) F := by
  obtain ⟨b,_,rfl⟩ := pull_jet ha
  rw [fromJet,eval_rename,e z hz]
  exact jets_eval g s z b
structure BaseReading (f : Raw) (P : Ideal R) (d w : ℕ) : Prop where
  speed : Speed (implicitMotor f) d w ![0,0]
  main : includeRaw f ∈ P
  live : includeRaw (pderiv 2 f) ∉ P
structure Shifted (f : Raw) (P : Ideal R) (x : K → Fin 5 → Ω) (g : Decoders) (s : K)
    (Γ : Finset K) : Prop where
  agrees : Agrees x g s Γ
  on : ∀ z ∈ Γ, x z ∈ zeroLocus Ω P
  static : ∀ z ∈ Γ, aeval (point g s z) (includeRaw f) = 0
  sep : ∀ z ∈ Γ, aeval (point g s z) (pderiv 2 (includeRaw f)) ≠ 0
theorem Shifted.weaken (q : Shifted f P x g s Γ) (hl : Λ ⊆ Γ) : Shifted f P x g s Λ :=
  ⟨fun z hz => q.agrees z (hl hz),fun z hz => q.on z (hl hz),
    fun z hz => q.static z (hl hz),fun z hz => q.sep z (hl hz)⟩
theorem Shifted.live (q : Shifted f P x g s Γ) (r : BaseReading f P d w) (z : K) (hz : z ∈ Γ) :
    eval (x z) (includeRaw (implicitMotor f).B) ≠ 0 := by
  rw [q.agrees.static r.speed.tile_B z hz]
  exact (implicit_sep _).mpr (q.sep z hz)
theorem Shifted.reads (q : Shifted f P x g s Γ) (r : BaseReading f P d w) :
    Reads x g Γ (includeRaw (implicitMotor f).B)
      (fun i => includeRaw ((implicitMotor f).num i)) 136504 := by
  have he := implicit_reads q.static (fun z hz => (implicit_sep _).mpr (q.sep z hz))
  intro z hz i hi
  rw [q.agrees.static (r.speed.tile_G i) z hz,q.agrees.static r.speed.tile_B z hz]
  exact he z hz i hi
theorem Shifted.active (q : Shifted f P x g s Γ) (r : BaseReading f P d w) (p : Graph P H) :
    Reads x g Γ (includeRaw (activeMotor H).B)
      (fun i => includeRaw ((activeMotor H).num i)) 136504 :=
  fun z hz i hi => p.recover r.main r.live (q.on z hz) (q.live r z hz) i _
    (q.reads r z hz i hi)
theorem Speed.mass (q : Speed M d w a)
    (ha : ∀ i, 0 < a i ∨ ∃ c : Ω, v (seedSlot slots i) - C c ∈ J)
    (hp : J.IsPrime) (hn : dim J = n)
    (hg : Geo.Packet g s t h) (hh : h ≤ 5433) (hs : Γ ⊆ t) (hi : Set.InjOn x ↑Γ)
    (hc : Reads x g Γ (includeRaw M.B) (fun i => includeRaw (M.num i)) 136504)
    (hb : ∀ z ∈ Γ, eval (x z) (includeRaw M.B) ≠ 0) :
    mass x Γ n J ≤ 65611^n * mixed J (List.replicate n (tile slots d w a 2)) :=
  ((Coverage.of_coordinates q.positive (q.positive.trans q.range) ha).ladder q.range
    q.tile_B (fun i _ => q.tile_G i)).mass_bound hg hh hs hc hb hi hp le_rfl hn
end Iris71.Geo.Ruling
end
end

/- IrisRulingCut -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset _root_.Twice.Atlas71 Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable {σ : Type} [Finite σ]
local notation "A" => MvPolynomial σ Ω
variable {x : K → σ → Ω} {P J : Ideal (MvPolynomial σ Ω)}
variable {L : List (Ideal (MvPolynomial σ Ω))} {u : Finset K}
variable {t n d : ℕ} {g : MvPolynomial σ Ω} {b : ℚ}
variable {D : Submodule Ω (MvPolynomial σ Ω)}
variable {l : List (Submodule Ω (MvPolynomial σ Ω))}
theorem mass_card (hp : P.IsPrime) (hd : dim P = n) (hz : ∀ z ∈ u, x z ∈ zeroLocus Ω P) :
    (u.card : ℚ) ≤ mass x u n P := by
  calc
    (u.card:ℚ) = ∑ _z ∈ u, (1:ℚ) := by simp
    _ ≤ mass x u n P := Finset.sum_le_sum (fun z hx => probe_lower hp hd (hz z hx))
theorem mass_cut (H : Divisor P g n L) (hl : ProperList l) (hlen : l.length = n)
    (hD : Good D) (hQ : g ∈ D)
    (ha : ∀ J ∈ L, mass x u n J ≤ b * mixed J l) (hb : 0 ≤ b)
    (hτ : ∀ z ∈ u, g ∈ thick (x z) t) :
    (t:ℚ) * mass x u (n+1) P ≤ b * mixed P (D::l) := by
  have hh : ∑ z ∈ u, (L.map ((probe (x z)).mass n)).sum ≤
      b * (L.map (fun J => mixed J l)).sum := by
    clear H
    induction L with
    | nil => simp
    | cons J L ih =>
      simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib,mul_add]
      exact add_le_add (ha J (List.mem_cons_self ..)) (ih (fun _ h => ha _ (List.mem_cons_of_mem _ h)))
  have hh' := H.globals _ _ hl hlen hD hQ
  refine le_trans ?_ (hh.trans (mul_le_mul_of_nonneg_left hh' hb))
  rw [mass,Finset.mul_sum]
  exact Finset.sum_le_sum fun z hz => H.germs _ _ (probe_order (hτ z hz))
theorem mass_subdivide (P : Ideal A) (x : K → σ → Ω) (u : Finset K) (n : ℕ) (p : K → Prop) :
    mass x u n P = mass x (u.filter p) n P + mass x (u.filter (fun z => ¬p z)) n P :=
  (Finset.sum_filter_add_sum_filter_not u p _).symm
theorem mass_filter (P : Ideal A) (x : K → σ → Ω) (u : Finset K) (n : ℕ) :
    mass x u n P = mass x (u.filter fun z => x z ∈ zeroLocus Ω P) n P :=
  (Finset.sum_subset (filter_subset _ _) (fun z hz hn =>
    probe_away (fun h => hn (mem_filter.mpr ⟨hz,h⟩)))).symm
theorem mass_curve (hp : P.IsPrime) (hd : dim P = 1) (hi : Set.InjOn x ↑u)
    (hD : Good D) (hQ : g ∈ D) (hg : g ∉ P)
    (hz : ∀ z ∈ u, aeval (x z) g = 0) : mass x u 1 P ≤ mixed P [D] := by
  obtain ⟨L,H⟩ := proper_cut (n:=0) hp hg hd
  have he := mass_cut H (l:=[]) (by simp [ProperList]) rfl hD hQ (b:=1)
    (fun J hj => by rw [one_mul];exact mass_zero (H.has J hj).1 (H.has J hj).2.2.2 hi)
    zero_le_one (fun z hz' => thick_one.mpr (hz z hz'))
  simpa using he
end Iris71.Geo.Ruling
end
end

/- IrisRulingSlice -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset _root_.Twice.Atlas71 Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
local notation "v" => MvPolynomial.X
variable {P J : Ideal R} {L : List (Ideal R)} {u : Finset K} {x : K → Fin 5 → Ω}
variable {g : R} {D E : System} {c : Ω}
theorem slicing_mem (c : Ω) : v 3 - C c ∈ S := by
  apply S.sub_mem
  · rw [S_varied,varied]
    exact Submodule.subset_span (by simp)
  exact Submodule.one_le.mpr S_good.1 (Submodule.mem_one.mpr ⟨c,rfl⟩)
theorem choose_slice (L : List (Ideal R)) :
    ∃ bad : Finset Ω, ∀ c ∉ bad, ∀ J ∈ L, J.IsPrime → v 3-C c ∉ J := by
  let pick (J : Ideal R) := if h : ∃ a : Ω, v 3-C a ∈ J then h.choose else 0
  refine ⟨L.toFinset.image pick,?_⟩
  intro c hc J hj hp hv
  have he : ∃ a : Ω, v 3-C a ∈ J := ⟨c,hv⟩
  have hh : v 3-C (pick J) ∈ J := by
    unfold pick;rw [dif_pos he];exact he.choose_spec
  have hz : C (pick J-c) ∈ J := by
    rw [map_sub]
    convert J.sub_mem hv hh using 1
    ring
  have hu : pick J = c := by
    by_contra hn
    exact hp.ne_top (Ideal.eq_top_of_isUnit_mem _ hz ((isUnit_iff_ne_zero.mpr
      (sub_ne_zero.mpr hn)).map _))
  exact hc (Finset.mem_image.mpr ⟨J,List.mem_toFinset.mpr hj,hu⟩)
theorem slice_thick (hs : ∀ z ∈ u, x z 3 = c) (z : K) (hz : z ∈ u) :
    v 3-C c ∈ thick (x z) 1 := by
  rw [thick_one,map_sub,aeval_X,aeval_C,hs z hz];exact sub_self _
theorem slice_main (hp : Parent P false) (hD : Good D) (hs : ∀ z ∈ u, x z 3 = c)
    (hz : ∀ z ∈ u, x z ∈ zeroLocus Ω P)
    (h : ∀ J : Ideal R, J.IsPrime → dim J = 2 → mass x u 2 J ≤ 65611^2 * mixed J [D,D]) :
    (u.card:ℚ) ≤ 65611^2 * mixed P [S,D,D] := by
  obtain ⟨L,H⟩ := proper_cut (n:=2) hp.prime (seed_first hp.seeds c) hp.size
  have hl : ProperList [D,D] := by simpa [ProperList] using hD
  have hh := mass_cut H hl rfl S_good (slicing_mem c)
    (fun J hj => h J (H.has J hj).1 (H.has J hj).2.2.2) (by norm_num) (slice_thick hs)
  rw [Nat.cast_one,one_mul] at hh
  exact (mass_card hp.prime hp.size hz).trans hh
theorem slice_error (hp : Parent P false) (hD : Good D) (hE : Good E)
    (hs : ∀ z ∈ u, x z 3 = c) (hz : ∀ z ∈ u, x z ∈ zeroLocus Ω P)
    (H : Divisor P (g^2) 2 L) (hq : g^2 ∈ D) (hg : ∀ z ∈ u, eval (x z) g = 0)
    (he : ∀ J ∈ L, J.IsPrime → v 3-C c ∉ J)
    (h : ∀ J : Ideal R, J.IsPrime → dim J = 1 → mass x u 1 J ≤ 65611 * mixed J [E]) :
    2*(u.card:ℚ) ≤ 65611 * mixed P [D,S,E] := by
  have hl : ProperList [E] := by simpa [ProperList] using hE
  have hh : ∀ J ∈ L, mass x u 2 J ≤ 65611 * mixed J [S,E] := by
    intro J hj
    obtain ⟨hj',_,_,hd⟩ := H.has J hj
    obtain ⟨L',H'⟩ := proper_cut (n:=1) hj' (he J hj hj') hd
    have ht := mass_cut H' hl rfl S_good (slicing_mem c)
      (fun J' hj => h J' (H'.has J' hj).1 (H'.has J' hj).2.2.2) (by norm_num) (slice_thick hs)
    simpa only [Nat.cast_one,one_mul] using ht
  have hτ (z : K) (hz : z ∈ u) : g^2 ∈ thick (x z) 2 := by
    rw [thick_eq_pow]
    exact Ideal.pow_mem_pow (thick_one.mpr (by rw [aeval_eq_eval];exact hg z hz)) _
  have hu := mass_cut H (hl.cons S_good) rfl hD hq hh (by norm_num) hτ
  rw [Nat.cast_ofNat] at hu
  exact (mul_le_mul_of_nonneg_left (mass_card hp.prime hp.size hz) (by norm_num)).trans hu
end Iris71.Geo.Ruling
end
end

/- IrisRulingCore -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset _root_.Twice.Atlas71 Atlas71.Multi Flow
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
local notation "v" => MvPolynomial.X
variable {P J : Ideal R} {L : List (Ideal R)} {Γ t : Finset K} {x : K → Fin 5 → Ω}
variable {g : Koala73.Slices.Decoders} {s : K} {d w a b h k l : ℕ}
variable {H f : Raw} {M : Motor} {c : Ω} {e : Fin 2 → ℕ}
theorem Speed.weaken (q : Speed M d w ![0,0]) : Speed M d w ![1,1] := by
  have ha : ∀ i, (![0,0] : Fin 2 → ℕ) i ≤ (![1,1]: Fin 2 → ℕ) i := by
    intro i;fin_cases i <;> decide
  exact ⟨q.positive,q.range,q.denominator.mono le_rfl le_rfl ha,
    q.force.mono le_rfl le_rfl ha,q.loss.mono le_rfl le_rfl ha⟩
theorem Speed.square (q : Speed M d w e) : includeRaw M.B^2 ∈ tile slots d w e 2 := by
  rw [sq];exact tile_mul q.tile_B q.tile_B
theorem Shifted.main (q : Shifted f P x g s Γ) (hp : Parent P false)
    (r : BaseReading f P d w) (p : Graph P H)
    (b₀ : Speed (activeMotor H) k l e) (ha : ∀ i, 0 < e i)
    (hg : Geo.Packet g s t h) (hh : h ≤ 5433) (hs : Γ ⊆ t) (hx : ∀ z ∈ Γ, x z 3 = c)
    (hn : ∀ z ∈ Γ, eval (x z) (includeRaw (Flow.slope H)) ≠ 0) :
    (Γ.card:ℚ) ≤ 65611^2 * mixed P [S,tile slots k l e 2,tile slots k l e 2] := by
  apply slice_main hp (box_good ..) hx q.on
  intro J hj hd
  exact b₀.mass (fun i => .inl (ha i)) hj hd hg hh hs (q.agrees.inj hg hs) (q.active r p) hn
theorem Shifted.error (q : Shifted f P x g s Γ) (hp : Parent P false)
    (r : BaseReading f P d w) (b₀ : Speed (activeMotor H) k l e)
    (hg : Geo.Packet g s t h) (hh : h ≤ 5433) (hs : Γ ⊆ t) (hx : ∀ z ∈ Γ, x z 3 = c)
    (hL : Divisor P (includeRaw (Flow.slope H)^2) 2 L)
    (he : ∀ J ∈ L, J.IsPrime → v 3-C c ∉ J)
    (hn : ∀ z ∈ Γ, eval (x z) (includeRaw (Flow.slope H)) = 0) :
    2*(Γ.card:ℚ) ≤ 65611 * mixed P [tile slots k l e 2,S,tile slots d w ![1,1] 2] := by
  apply slice_error hp (box_good ..) (box_good ..) hx q.on hL b₀.square hn he
  intro J hj hd
  have ha : ∀ i, 0 < (![1,1]: Fin 2 → ℕ) i := by intro i;fin_cases i <;> decide
  have hc := r.speed.weaken.mass (fun i => .inl (ha i)) hj hd hg hh hs (q.agrees.inj hg hs)
    (q.reads r) (q.live r)
  rw [pow_one] at hc;exact hc
def Core (P : Ideal R) (d w k l : ℕ) (e : Fin 2 → ℕ) :=
  65611^2 * mixed P [S,tile slots k l e 2,tile slots k l e 2] +
    65611/2 * mixed P [tile slots k l e 2,S,tile slots d w ![1,1] 2]
theorem Shifted.core (q : Shifted f P x g s Γ) (hp : Parent P false)
    (r : BaseReading f P d w) (p : Graph P H)
    (b₀ : Speed (activeMotor H) k l e) (ha : ∀ i, 0 < e i)
    (hg : Geo.Packet g s t h) (hh : h ≤ 5433) (hs : Γ ⊆ t) (hx : ∀ z ∈ Γ, x z 3 = c)
    (hL : Divisor P (includeRaw (Flow.slope H)^2) 2 L)
    (he : ∀ J ∈ L, J.IsPrime → v 3-C c ∉ J) :
    (Γ.card:ℚ) ≤ Core P d w k l e := by
  let u z := eval (x z) (includeRaw (Flow.slope H)) = 0
  let Λ := Γ.filter u
  let Λ' := Γ.filter fun z => ¬u z
  have hl : Λ ⊆ Γ := filter_subset _ _
  have hl' : Λ' ⊆ Γ := filter_subset _ _
  have h₁ := (q.weaken hl').main hp r p b₀ ha hg hh (hl'.trans hs)
    (fun z hz => hx z (hl' hz)) (fun _ hz => (mem_filter.mp hz).2)
  have h₂ := (q.weaken hl).error hp r b₀ hg hh (hl.trans hs)
    (fun z hz => hx z (hl hz)) hL he (fun _ hz => (mem_filter.mp hz).2)
  have hc : (Λ.card:ℚ) + Λ'.card = Γ.card := by exact_mod_cast card_filter_add_card_filter_not u
  unfold Core
  linarith only [hc,h₁,h₂]
end Iris71.Geo.Ruling
end
end

/- AtlasLast71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Last
open MvPolynomial Finset
open scoped Classical
variable {k : Type} [Field k] {n i : ℕ}
local notation "B" => MvPolynomial (Fin n) k
local notation "A" => MvPolynomial (Fin (n+1)) k
variable {P : Ideal (MvPolynomial (Fin (n+1)) k)} {F : MvPolynomial (Fin (n+1)) k}
def roll (k : Type) [Field k] (n : ℕ) :
    MvPolynomial (Fin (n+1)) k ≃ₐ[k] Polynomial (MvPolynomial (Fin n) k) :=
  (renameEquiv k (finRotate (n+1))).trans (finSuccEquiv k n)
theorem roll_eq (f : A) : roll k n f = finSuccEquiv k n (rename (finRotate (n+1)) f) := rfl
theorem shift_rotate (i : Fin n) : finRotate (n+1) i.castSucc = i.succ := finRotate_of_lt i.isLt
theorem roll_degree (f : A) : (roll k n f).natDegree = degreeOf (Fin.last n) f := by
  rw [roll_eq,natDegree_finSuccEquiv,←finRotate_last,degreeOf_rename_of_injective
    (finRotate (n+1)).injective]
theorem roll_rename (f : B) : roll k n (rename Fin.castSucc f) = Polynomial.C f := by
  let h : B →ₐ[k] Polynomial B := (roll k n).toAlgHom.comp (rename Fin.castSucc)
  let h' : B →ₐ[k] Polynomial B := Polynomial.CAlgHom
  have he : h = h' := by
    ext i : 1
    change roll k n (rename Fin.castSucc (MvPolynomial.X i)) = Polynomial.C (MvPolynomial.X i)
    rw [roll_eq,rename_X,rename_X,shift_rotate,finSuccEquiv_X_succ]
  exact AlgHom.congr_fun he f
theorem roll_eval (x : Fin n → k) (y : k) (f : A) :
    eval (Fin.snoc (α:=fun _ => k) x y) f =
      Polynomial.eval y (Polynomial.map (eval x) (roll k n f)) := by
  rw [roll_eq,←eval_eq_eval_mv_eval',eval_rename,Fin.snoc_eq_cons_rotate]
  rfl
theorem roll_support {d : Fin n →₀ ℕ}
    (h : d ∈ ((roll k n F).coeff i).support) :
    ∃ m ∈ F.support, ∀ j : Fin n, d j = m j.castSucc := by
  rw [roll_eq,mem_support_coeff_finSuccEquiv,support_rename_of_injective
    (finRotate (n+1)).injective] at h
  obtain ⟨m,hm,he⟩ := mem_image.mp h
  refine ⟨m,hm,fun j => ?_⟩
  have hv := Finsupp.mapDomain_apply_of_injective (finRotate (n+1)).injective m j.castSucc
  rw [he,shift_rotate,Finsupp.cons_succ] at hv
  exact hv
end Atlas71.Last
end
end

/- AtlasLastResult71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Last
open MvPolynomial Finset
open scoped Classical
variable {k : Type} [Field k] {n i : ℕ}
local notation "B" => MvPolynomial (Fin n) k
local notation "A" => MvPolynomial (Fin (n+1)) k
variable {P : Ideal (MvPolynomial (Fin (n+1)) k)} {F : MvPolynomial (Fin (n+1)) k}
theorem ideal_root [IsAlgClosed k] {I : Ideal (Polynomial k)} (h : (1:Polynomial k) ∉ I) :
    ∃ y : k, ∀ f ∈ I, Polynomial.eval y f = 0 := by
  let D := Submodule.IsPrincipal.generator I
  have hs : Ideal.span {D} = I := Ideal.span_singleton_generator I
  have hd : D.degree ≠ 0 := by
    intro he
    have hn : D ≠ 0 := fun he' => by simp [he'] at he
    have hd := Polynomial.eq_C_of_natDegree_eq_zero
      (show D.natDegree = 0 by rw [Polynomial.natDegree,he];rfl)
    have hc : D.coeff 0 ≠ 0 := fun hz => hn (by rw [hd,hz,map_zero])
    have hu : IsUnit D := by exact hd.symm ▸ (isUnit_iff_ne_zero.mpr hc).map Polynomial.C
    exact h (by rw [←hs,Ideal.mem_span_singleton];exact hu.dvd)
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_root D hd
  refine ⟨y,?_⟩
  intro f hf
  rw [←hs,Ideal.mem_span_singleton] at hf
  obtain ⟨g,rfl⟩ := hf
  rw [Polynomial.eval_mul,hy.eq_zero,zero_mul]
theorem eliminate (hf : F ∈ P) (hg : 0 < degreeOf (Fin.last n) F) {G : A} (h : G ∈ P) :
    (roll k n F).resultant (roll k n G) (roll k n F).natDegree (roll k n G).natDegree ∈
      P.comap (rename Fin.castSucc : B →ₐ[k] A) := by
  have hn : (roll k n F).natDegree ≠ 0 := by rw [roll_degree];exact hg.ne'
  obtain ⟨p,q,_,_,he⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant (roll k n F) (roll k n G)
    le_rfl le_rfl (.inl hn)
  rw [←roll_rename] at he
  have he' := congrArg (roll k n).symm he
  rw [map_add,map_mul,map_mul,AlgEquiv.symm_apply_apply,AlgEquiv.symm_apply_apply,
    AlgEquiv.symm_apply_apply] at he'
  rw [Ideal.mem_comap,←he']
  exact P.add_mem (Ideal.mul_mem_right _ _ hf) (Ideal.mul_mem_right _ _ h)
theorem lift_point [IsAlgClosed k] {x : Fin n → k}
    (hx : ∀ f : B, rename Fin.castSucc f ∈ P → eval x f = 0)
    (hf : F ∈ P) (hg : 0 < degreeOf (Fin.last n) F)
    (hc : eval x (roll k n F).leadingCoeff ≠ 0) :
    ∃ y : k, ∀ f ∈ P, eval (Fin.snoc (α:=fun _ => k) x y) f = 0 := by
  let φ := (Polynomial.mapRingHom (eval x)).comp (roll k n).toRingEquiv.toRingHom
  have hs : Function.Surjective φ :=
    (Polynomial.map_surjective _ (show Function.Surjective (eval x)
      from fun c => ⟨MvPolynomial.C c,eval_C _⟩)).comp (roll k n).surjective
  have hn : (1:Polynomial k) ∉ P.map φ := by
    intro h
    obtain ⟨G,hG,he⟩ := (Ideal.mem_map_iff_of_surjective φ hs).mp h
    have hr := hx _ (eliminate hf hg hG)
    change Polynomial.map (eval x) (roll k n G) = 1 at he
    rw [←Polynomial.resultant_map_map,he,←Polynomial.C_1,Polynomial.resultant_C_right,
      Polynomial.coeff_map,one_pow,mul_one] at hr
    exact pow_ne_zero _ hc hr
  obtain ⟨y,hy⟩ := ideal_root hn
  refine ⟨y,fun f h => ?_⟩
  rw [roll_eval]
  exact hy (φ f) (Ideal.mem_map_of_mem φ h)
end Atlas71.Last
end
end

/- AtlasLastImage71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Atlas71.Last
open MvPolynomial (aeval eval mem_vars_rename mem_vars_iff_degreeOf_ne_zero)
local notation "FourJet" => MvPolynomial (Fin 4) Ω
local notation "appendS" => (rename Fin.castSucc : JetRing →ₐ[Ω] FourJet)
local notation "appendT" => (rename Fin.castSucc : FourJet →ₐ[Ω] R)
variable {ξ : Fin 5 → Ω} {δ : Fin 4 → Ω} {δ₀ : Fin 3 → Ω} {v₀ : Ω}
def thinMap : Fin 3 → Fin 4 := ![0,1,3]
theorem thinMap_inj : Function.Injective thinMap := by
  intro i j he;fin_cases i <;> fin_cases j <;> simp [thinMap] at *
theorem PlaneLaw.thin (q : PlaneLaw P F d) (hb : 1 ≤ planeB F) :
    (P.comap appendT).comap (rename thinMap : JetRing →ₐ[Ω] FourJet) = ⊥ := by
  apply eq_bot_iff.mpr
  intro f hf
  let v : Fin 3 → Fin 5 := Fin.castSucc ∘ thinMap
  let G : R := rename v f
  have h : G ∈ P := by
    change rename Fin.castSucc (rename thinMap f) ∈ P at hf
    rwa [MvPolynomial.rename_rename] at hf
  have he (i : Fin 5) (hi : ∀ j, v j ≠ i) : degreeOf i G = 0 := by
    by_contra hn
    obtain ⟨j,_,hj⟩ := mem_vars_rename v f (mem_vars_iff_degreeOf_ne_zero.mpr hn)
    exact hi j hj
  have hw := he 2 (by intro j;fin_cases j <;> decide)
  have ht := he 4 (by intro j;fin_cases j <;> decide)
  have hz : G = 0 := by
    by_contra hn
    obtain ⟨g,hg⟩ := (q.test G hw).mp h
    rw [hg] at hn ht
    rw [MvPolynomial.degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at ht
    unfold planeB at hb
    omega
  rw [Ideal.mem_bot]
  exact MvPolynomial.rename_injective v (Fin.castSucc_injective 4 |>.comp thinMap_inj)
    (hz.trans (map_zero _).symm)
theorem PlaneLaw.proj_dim (hp : Parent P false) (q : PlaneLaw P F d) (hb : 1 ≤ planeB F) :
    dim (P.comap appendT) = 3 := by
  have hu := dim_pullback appendT hp.prime
  have hl := dim_pullback (rename thinMap : JetRing →ₐ[Ω] FourJet) (hp.prime.comap appendT)
  rw [q.thin hb,dim_zero_ideal,Fintype.card_fin] at hl
  exact le_antisymm (hu.trans hp.size.le) hl
theorem nested_cast (f : JetRing) : appendT (appendS f) = fromJet f := by
  rw [MvPolynomial.rename_rename]
  have he : (Fin.castSucc ∘ Fin.castSucc : Fin 3 → Fin 5) = xSlot slots := by
    funext i;fin_cases i <;> rfl
  rw [he]
theorem PlaneLaw.cylinder (hp : Parent P false) (q : PlaneLaw P F d) (hb : 1 ≤ planeB F)
    (hξ : ∀ f ∈ P, aeval ξ f = 0) (hδ : ∀ i : Fin 3, δ i.castSucc = ξ (xSlot slots i))
    (g : FourJet) (hg : appendT g ∈ P) : eval δ g = 0 := by
  obtain ⟨u,a,b,hu⟩ := jet_law hp
  obtain ⟨v,hv,he⟩ := prime_view hp.prime (Fin.castSucc_injective 4)
    (show dim (P.comap appendT)+1 = Fintype.card (Fin 4) by rw [q.proj_dim hp hb,Fintype.card_fin])
  have h₀ (w : FourJet) (hw : appendT w ∈ P) : v ∣ w := by
    have ht : w ∈ P.comap appendT := hw
    rw [he,Ideal.mem_span_singleton] at ht
    exact ht
  have hv' : appendT v ∣ fromJet u := by
    rw [←nested_cast]
    exact map_dvd _ (h₀ _ (by rw [nested_cast];exact hu.mem))
  have hh : fromJet u ∣ appendT g :=
    ((hu.prime.irreducible.dvd_iff.mp hv').resolve_left hv.not_isUnit).dvd.trans
      (map_dvd appendT (h₀ g hg))
  have hi' : appendS u ∣ g := by
    obtain ⟨t,ht⟩ := hh
    rw [←nested_cast] at ht
    have hx := congrArg (roll Ω 4) ht
    rw [map_mul,roll_rename,roll_rename] at hx
    have hm := congrArg (Polynomial.eval 0) hx
    rw [Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_C] at hm
    exact ⟨_,hm⟩
  have hx := hξ _ hu.mem
  rw [fromJet,MvPolynomial.aeval_rename,← show δ ∘ Fin.castSucc = ξ ∘ xSlot slots from funext hδ] at hx
  obtain ⟨t,ht⟩ := hi'
  rw [ht,map_mul,MvPolynomial.eval_rename]
  change eval (δ ∘ Fin.castSucc) u = 0 at hx
  rw [hx,zero_mul]
end Iris71.Geo
end
end

/- AtlasLastTop71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Atlas71.Last
open MvPolynomial (aeval eval mem_vars_rename mem_vars_iff_degreeOf_ne_zero)
local notation "FourJet" => MvPolynomial (Fin 4) Ω
local notation "appendS" => (rename Fin.castSucc : JetRing →ₐ[Ω] FourJet)
local notation "appendT" => (rename Fin.castSucc : FourJet →ₐ[Ω] R)
variable {ξ : Fin 5 → Ω} {δ : Fin 4 → Ω} {δ₀ : Fin 3 → Ω} {v₀ : Ω}
def topT (F : R) : FourJet := (roll Ω 4 F).leadingCoeff
def topS (F : R) : JetRing := (roll Ω 3 (topT F)).leadingCoeff
theorem topS_mem {m : Fin 3 →₀ ℕ} (h : m ∈ (topS F).support) :
    ∃ y ∈ F.support, ∀ i : Fin 3, m i = y (xSlot slots i) := by
  obtain ⟨w,hw,he⟩ := roll_support (F:=topT F) (i:=(roll Ω 3 (topT F)).natDegree) h
  obtain ⟨y,hy,hq⟩ := roll_support (F:=F) (i:=(roll Ω 4 F).natDegree) hw
  refine ⟨y,hy,fun i => (he i).trans ?_⟩
  have hh : i.castSucc.castSucc = xSlot slots i := by fin_cases i <;> rfl
  rw [← hh,hq]
theorem topS_clean (q : PlaneLaw P F d) :
    fromJet (topS F) ≠ 0 ∧ degreeOf 2 (fromJet (topS F)) = 0 ∧
    planeX (fromJet (topS F)) ≤ planeX F := by
  have hx : topT F ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr ((map_ne_zero_iff _ (roll Ω 4).injective).mpr q.prime.ne_zero)
  have hy : topS F ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr ((map_ne_zero_iff _ (roll Ω 3).injective).mpr hx)
  have hi : Function.Injective fromJet := MvPolynomial.rename_injective _ jet_inj
  refine ⟨(map_ne_zero_iff _ hi).mpr hy,?_,?_⟩
  · change degreeOf (xSlot slots 2) (fromJet (topS F)) = 0
    rw [fromJet,MvPolynomial.degreeOf_rename_of_injective jet_inj]
    apply Nat.eq_zero_of_le_zero
    apply MvPolynomial.degreeOf_le_iff.mpr
    intro m hm
    obtain ⟨y,hy',h⟩ := topS_mem hm
    rw [h]
    exact MvPolynomial.degreeOf_le_iff.mp q.free.le _ hy'
  unfold planeX wt fromJet
  rw [MvPolynomial.support_rename_of_injective jet_inj]
  apply Finset.sup_le
  intro m hm
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hm
  obtain ⟨y,hy',he⟩ := topS_mem hx'
  apply le_trans _ (Finset.le_sup (f:=jetF slots) hy')
  simp only [jetF,Finsupp.mapDomain_apply_of_injective jet_inj,he,le_refl]
def jetAt (ξ : Fin 5 → Ω) : Fin 3 → Ω := ξ ∘ xSlot slots
def toSeed (ξ : Fin 5 → Ω) (a : Ω) : Fin 4 → Ω :=
  Fin.snoc (α:=fun _ => Ω) (jetAt ξ) a
def topPoly (F : R) (ξ : Fin 5 → Ω) :=
  Polynomial.map (eval (jetAt ξ)) (roll Ω 3 (topT F))
theorem topPoly_ne (h : aeval ξ (fromJet (topS F)) ≠ 0) : topPoly F ξ ≠ 0 := by
  intro he
  have hh := congrArg (fun f : Polynomial Ω => f.coeff (roll Ω 3 (topT F)).natDegree) he
  simp only [topPoly,Polynomial.coeff_map,Polynomial.coeff_zero] at hh
  rw [fromJet,MvPolynomial.aeval_rename] at h
  exact h hh
theorem PlaneLaw.free_choice (hp : Parent P false) (q : PlaneLaw P F d) (hb : 1 ≤ planeB F)
    (hξ : ∀ f ∈ P, aeval ξ f = 0) (hv : Polynomial.eval v₀ (topPoly F ξ) ≠ 0) :
    ∃ y : Ω, ![ξ 0,ξ 1,ξ 2,v₀,y] ∈ MvPolynomial.zeroLocus Ω P := by
  let δ := toSeed ξ v₀
  have hh := q.cylinder hp hb hξ (δ:=δ) (by
    intro i
    exact Fin.snoc_castSucc _ _ _)
  have hc : eval δ (roll Ω 4 F).leadingCoeff ≠ 0 := by
    change eval (toSeed ξ v₀) (topT F) ≠ 0
    rw [toSeed,roll_eval]
    exact hv
  obtain ⟨y,hy⟩ := lift_point (n:=4) hh q.mem hb hc
  refine ⟨y,?_⟩
  have he : ![ξ 0,ξ 1,ξ 2,v₀,y] = Fin.snoc (α:=fun _ => Ω) δ y := by
    funext i
    fin_cases i <;> rfl
  rw [he,MvPolynomial.mem_zeroLocus_iff]
  exact hy
end Iris71.Geo
end
end

/- AtlasFixedLift71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open _root_.Twice.Atlas71 Atlas71.Multi _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable {p : Parameters} {c : Phase} {D₁ : Catalog}
variable {ρ : Entry}
variable {tab : Layers (val p.mass)}
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {u : κ → Entry} {B₀ : Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {J₁ : Ideal R} {Γ' : Finset K} {τ : ℚ}
open Atlas71.Last
open MvPolynomial (aeval eval mem_vars_rename mem_vars_iff_degreeOf_ne_zero)
local notation "FourJet" => MvPolynomial (Fin 4) Ω
local notation "appendS" => (rename Fin.castSucc : JetRing →ₐ[Ω] FourJet)
local notation "appendT" => (rename Fin.castSucc : FourJet →ₐ[Ω] R)
variable {ξ : Fin 5 → Ω} {δ : Fin 4 → Ω} {δ₀ : Fin 3 → Ω} {v₀ : Ω}
theorem fixed_lift (hp : Parent P false) (_hd : dim (planeIdeal P) = 3)
    (q : PlaneLaw P F d) (hb : 1 ≤ planeB F) (pk : Packet g w₀ Γ h) (ht : Tuning c h)
    (hs : Γ' ⊆ Γ) (hz : On g w₀ P Γ') (bad : Finset Ω) :
    ∃ a : Ω, a ∉ bad ∧ ∃ Λ : Finset K, Λ ⊆ Γ' ∧ Γ'.card ≤ Λ.card + 546500*(planeX F)^2 ∧
      ∀ z ∈ Λ, ∃ b : Ω, ![point g w₀ z 0,point g w₀ z 1,point g w₀ z 2,a,b] ∈
        MvPolynomial.zeroLocus Ω P := by
  by_cases hd : planeX F < p7000
  · let H := fromJet (topS F)
    let ok := fun z => aeval (point g w₀ z) H ≠ 0
    let Λ := Γ'.filter ok
    let holes : Finset Ω := Λ.biUnion fun z => (topPoly F (point g w₀ z)).roots.toFinset
    obtain ⟨a,ha⟩ := Infinite.exists_notMem_finset (bad ∪ holes)
    refine ⟨a,fun h => ha (mem_union_left _ h),Λ,filter_subset ..,?_,?_⟩
    · obtain ⟨hn,hw,hx⟩ := topS_clean q
      have hc := static_plane_count pk ht
        (show Γ'.filter (fun z => ¬ok z) ⊆ Γ from (filter_subset ..).trans hs)
        hn hw (fixed_jet _) (hx.trans_lt hd) (fun z h => not_ne_iff.mp (mem_filter.mp h).2)
      have hl : (Γ'.filter fun z => ¬ok z).card ≤ 546500*(planeX F)^2 := by
        exact_mod_cast hc.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hx) _) (by norm_num))
      exact (card_filter_add_card_filter_not ok).symm.trans_le (Nat.add_le_add_left hl _)
    intro z h
    obtain ⟨hu,hm⟩ := mem_filter.mp h
    refine q.free_choice hp hb (hz z hu) ?_
    intro he
    have ht' := (Polynomial.mem_roots (topPoly_ne (F:=F) (ξ:=point g w₀ z) hm)).mpr he
    exact ha (mem_union_right _ (mem_biUnion.mpr ⟨z,h,Multiset.mem_toFinset.mpr ht'⟩))
  obtain ⟨a,ha⟩ := Infinite.exists_notMem_finset bad
  refine ⟨a,ha,∅,empty_subset _,?_,fun z hz => (notMem_empty z hz).elim⟩
  have hl : p7000 ≤ planeX F := le_of_not_gt hd
  have hh := card_le_card hs
  obtain ⟨_,_,_,_,_,_,_,_,hΓ,_⟩ := pk
  rw [←hΓ] at hh
  rw [card_empty,zero_add]
  exact hh.trans (le_trans (by decide : 250500000000000000 ≤ 546500*p7000^2)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl 2)))
end Iris71.Geo
end
end

/- IrisRulingLift -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset _root_.Twice.Atlas71 Atlas71.Multi Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices
open scoped Classical
local notation "v" => MvPolynomial.X
variable {P : Ideal R} {F : R} {Γ t : Finset K} {g : Decoders} {s : K}
variable {d w j h : ℕ} {H f : Raw} {c : Dual.Phase}
def pins (F : R) : Fin 2 → ℕ := ![planeA F+1,planeB F]
theorem graph_speed (q : PlaneLaw P F j) (l : Lift F H) (hy : 1 ≤ planeY F) :
    Speed (activeMotor H) (planeX F) (planeY F) (pins F) := by
  apply active_speed _ hy q.xy
  apply bound_iff.mpr
  intro m hm
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := l.fits q.free _ hm
  change _ ∧ _ ∧ m 3 ≤ planeA F+1 ∧ m 4 ≤ planeB F
  omega
theorem regular_graph (hp : Parent P false) (hd : dim (planeIdeal P) = 3)
    (q : PlaneLaw P F j) (hy : 1 ≤ planeY F) (hb : 1 ≤ planeB F)
    (p : Graph P H) (l : Lift F H) (r : BaseReading f P d w)
    (hg : Geo.Packet g s t h) (ht : Tuning c h)
    (hs : Γ ⊆ t) (hz : On g s P Γ)
    (he : ∀ z ∈ Γ, aeval (point g s z) (pderiv 2 (includeRaw f)) ≠ 0) :
    (Γ.card:ℚ) ≤ Core P d w (planeX F) (planeY F) (pins F) + 546500*(planeX F:ℚ)^2 := by
  have hn : includeRaw (Flow.slope H)^2 ∉ P := fun h => p.live (hp.prime.mem_of_pow_mem 2 h)
  obtain ⟨L,hL⟩ := proper_cut (n:=2) hp.prime hn hp.size
  obtain ⟨bad,hbad⟩ := choose_slice L
  obtain ⟨a,ha,Λ,hl,hc,hx⟩ := fixed_lift hp hd q hb hg ht hs hz bad
  choose! b hb' using hx
  let x (z : K) := ![point g s z 0,point g s z 1,point g s z 2,a,b z]
  have hq : Shifted f P x g s Λ := by
    refine ⟨?_,hb',fun z hm => hz z (hl hm) _ r.main,fun z hm => he z (hl hm)⟩
    intro z hm
    ext i
    fin_cases i <;> rfl
  have hu : ∀ i, 0 < pins F i := by
    intro i
    fin_cases i
    · exact Nat.succ_pos _
    exact hb
  have hl' := hq.core hp r p (graph_speed q l hy) hu hg ht.high (hl.trans hs)
    (c:=a) (fun _ _ => rfl) hL (hbad a ha)
  refine le_trans ?_ (add_le_add hl' (le_refl _))
  exact_mod_cast hc
end Iris71.Geo.Ruling
end
end

/- IrisRulingHigher -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset _root_.Twice.Atlas71 Atlas71.Multi Flow
open _root_.Twice.Atlas71.Physical (threeSlots)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices
open scoped Classical
variable {H : Raw} {d w n h : ℕ} {M : Motor}
variable {J : Ideal JetRing} {g : Decoders} {s : K} {t Γ : Finset K} {f : JetRing}
def stage (d w : ℕ) := tile threeSlots (2*d) (2*w) (fun _ => 0) 2
theorem stage_good (d w : ℕ) : Good (stage d w) := box_good ..
def partials (f : JetRing) : ℕ → JetRing
  | 0 => f
  | i+1 => pderiv 2 (partials f i)
def visible (f : JetRing) (y : Fin 3 → Ω) := ∃ i, aeval y (partials f i) ≠ 0
theorem partials_from (f : JetRing) (i : ℕ) :
    pderiv 2 (fromJet (partials f i)) = fromJet (partials f (i+1)) :=
  pderiv_rename jet_inj 2 (partials f i)
theorem partials_raw (hf : includeRaw H = fromJet f) (hq : Bound H d w ![0,0]) (i : ℕ) :
    ∃ U : Raw, includeRaw U = fromJet (partials f i) ∧ Bound U d w ![0,0] := by
  induction i with
  | zero => exact ⟨H,hf,hq⟩
  | succ i ih =>
    obtain ⟨U,hu,hb⟩ := ih
    refine ⟨pderiv 2 U,?_,hb.third.mono_idx (Nat.sub_le ..)⟩
    rw [←partials_from,←hu,includeRaw,pderiv_map]
theorem partials_mem (hf : includeRaw H = fromJet f) (hq : Bound H d w ![0,0]) (i : ℕ) :
    partials f i ∈ stage d w := by
  obtain ⟨U,hu,hb⟩ := partials_raw hf hq i
  have ht := bound_raw.mp hb
  rw [hu,fromJet_mem] at ht
  exact box_incl threeSlots (by omega) (by omega) (fun i => Fin.elim0 i) ht
theorem partials_eval (g : Decoders) (s z : K) (f : JetRing) :
    aeval (point g s z) (fromJet f) = aeval (jets g s z) f := by
  rw [aeval_eq_eval,aeval_eq_eval,jets_eval]
theorem jet_mass (hw : 1 ≤ w) (hd : w ≤ d) (hF : Bound H d w ![0,0])
    (hp : J.IsPrime) (hn : dim J = 1) (hg : Geo.Packet g s t h) (hh : h ≤ 5433) (hs : Γ ⊆ t)
    (hz : ∀ z ∈ Γ, aeval (point g s z) (includeRaw H) = 0)
    (hb : ∀ z ∈ Γ, aeval (point g s z) (pderiv 2 (includeRaw H)) ≠ 0) :
    mass (jets g s) Γ 1 J ≤ 65611 * mixed J [stage d w] := by
  have he : ∀ z ∈ Γ, eval (point g s z) (includeRaw (implicitMotor H).B) ≠ 0 :=
    fun z hz => (implicit_sep _).mpr (hb z hz)
  have hc := implicit_reads hz he
  have hq := implicit_speed hF hw hd
  have h₂ : (fun i => 2 * (![0,0] : Fin 2 → ℕ) i) = ![0,0] := by
    ext i;fin_cases i <;> simp
  rw [h₂] at hq
  obtain ⟨A,hA,ha⟩ := pull_jet hq.tile_B
  choose G hG hg' using fun i => pull_jet (hq.tile_G i)
  have hh' : Coverage J threeSlots (2*d) (2*w) (fun _ => 0) :=
    Coverage.of_coordinates hq.positive (hq.positive.trans hq.range) (fun i => Fin.elim0 i)
  have hu := hh'.ladder hq.range hA (fun i _ => hG i)
  rw [←pow_one (65611:ℚ)]
  refine hu.mass_bound hg hh hs ?_ ?_ (jets_inj hg hs) hp le_rfl hn
  · intro z hz i hi
    rw [jets_eval,jets_eval,hg',ha];exact hc z hz i hi
  intro z hz
  rw [jets_eval,ha];exact he z hz
end Iris71.Geo.Ruling
end
end
end Twice
